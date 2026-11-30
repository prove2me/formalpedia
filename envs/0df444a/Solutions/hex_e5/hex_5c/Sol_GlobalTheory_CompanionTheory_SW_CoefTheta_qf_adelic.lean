-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.CoefTheta.qf_adelic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:51:41.594134+00:00
-- url     : https://prove2.me/submissions/d6e5b730-7f46-4b40-acad-fe9d7365cf16

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_c9.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeFundamentalDomainVolumeStatement
import Definitions.hex_a1.hex_b4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ThetaAverageExpectedCountStatement
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_71.hex_cc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RealQuadraticFormLemma
import Theorems.hex_3d.hex_8e.Thm_GlobalTheory_CompanionTheory_SW_CoefTheta_quad_orth
import Theorems.hex_17.hex_ec.Thm_GlobalTheory_CompanionTheory_SW_CoefTheta_dot_map
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.CoefTheta
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.CoefTheta
theorem _root_.solution {B : Matrix ι ι F} {gf : Matrix ι ι (A F)} (hO : gfᵀ * Bf B * gf = Bf B) (z : ι → F) :
    qf (hf F) (Bf B) (gf *ᵥ fun j => algebraMap F (A F) (z j)) =
      algebraMap F (A F) (qf (1 / 2 : F) B z) := by
  unfold qf
  rw [quad_orth, hO, map_mul]
  congr 1
  exact dot_map (algebraMap F (A F)) B z
end GlobalTheory.CompanionTheory.SW.CoefTheta
