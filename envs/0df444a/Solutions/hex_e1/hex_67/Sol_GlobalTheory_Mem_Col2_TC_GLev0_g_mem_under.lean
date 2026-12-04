-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.GLev0.g_mem_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:16:45.903964+00:00
-- url     : https://prove2.me/submissions/fd7d72b9-3d2b-4fde-96fb-c9a674b1fcad

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_37.hex_4c.Thm_GlobalTheory_Mem_Col2_TC_GLev0_g_mem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable (I : TC B X)
namespace GlobalTheory.Mem.Col2.TC.GLev0
theorem _root_.solution {i : Fin 2} {w : HeightOneSpectrum (𝓞 B.host.E)} (hw : w ∈ (B.primes X).vG i) :
    (B.host.g i : 𝓞 B.host.F) ∈ (w.under (𝓞 B.host.F)).asIdeal := by
  show (B.host.g i : 𝓞 B.host.F) ∈ w.asIdeal.comap (algebraMap (𝓞 B.host.F) (𝓞 B.host.E))
  rw [Ideal.mem_comap, map_natCast]
  exact g_mem hw
end GlobalTheory.Mem.Col2.TC.GLev0
