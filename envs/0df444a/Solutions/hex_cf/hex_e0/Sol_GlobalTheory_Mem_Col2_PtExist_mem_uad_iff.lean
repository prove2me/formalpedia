-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.PtExist.mem_uad_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:39:06.362217+00:00
-- url     : https://prove2.me/submissions/1cad9ad0-faec-48c9-9667-9d3bde347435

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_6b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDual
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.PtExist
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "ι" => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)
variable [StarRing E] (hc : CMData F E)
local notation "σ" => Formalism.UG.sigR (CMData.sig hc) (FiniteAdeleRing (𝓞 F) F)
variable (Q : Finset (HeightOneSpectrum (𝓞 E)))
variable {hc Q} {n : ℕ}
namespace GlobalTheory.Mem.Col2.PtExist
theorem _root_.solution (g : GL (Fin n) (AfE F E)) :
    g ∈ UAd hc n ↔ Formalism.UG.cT σ (g : Matrix (Fin n) (Fin n) (AfE F E)) * g = 1 := by
  show Formalism.UG.cT σ (g : Matrix (Fin n) (Fin n) (AfE F E)) * (1 : Matrix (Fin n) (Fin n) E).map ι * g =
    (1 : Matrix (Fin n) (Fin n) E).map ι ↔ _
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one]
end GlobalTheory.Mem.Col2.PtExist
