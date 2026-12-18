-- Prove2me | solution 1 for GlobalTheory.ShFam.KitCheck.deg_defect
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:10:45.052105+00:00
-- url     : https://prove2.me/submissions/cb8ae146-74ea-42bd-8f1f-79180cb15ea0

import Mathlib
import Definitions.hex_3c.hex_a3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsKitWithKitWith
import Definitions.hex_12.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SSupCompSecId
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_79.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagNonempty
import Definitions.hex_9f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyToroidalBoundaryDataOfSncStatement
import Definitions.hex_31.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundaryOfTorusDataStatement
import Definitions.hex_e3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAt
import Definitions.hex_90.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCastMemNonunitsOfInduces
import Definitions.hex_74.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBettiOfFlatStatement
import Definitions.hex_e4.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatSectionIsFlatStatement
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_93.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotMemPlaceholder
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_45.hex_95.Thm_Formalism_L2_Geo_IsoSp_rank_eq
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjVar GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.KitCheck
variable {D : D7}
variable {st : StFams D} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} {L : CmList A} {jC : JC D}
namespace GlobalTheory.ShFam.KitCheck
theorem _root_.solution {F : StFam S κ} {k : KitT s L jC} {d : s.Comp → D.what₂.Tau → ℝ} {x : ToroidalCompactificationData s} {P : PolOf x k.Φ}
    {cts : Ats S κ} {hj : jC.Pinned} {hA : AdmEx S κ} (h : IsKitWith F s L jC k d x P cts hj hA) (c : s.Comp)
    (τ : D.what₂.Tau) : d c τ = degFrame s k.Φ (metsOf x k.Φ) c τ +
      ((N - j : ℕ) : ℝ) * (2 * Real.log (placeRankTwoOne.rdK D) - Real.log D.host.rdE) := by
  have hq : S.Dw.q = N - j := by have := S.p_eq; have := S.rank_eq; omega
  have h0 : (0 : ℝ) < |(discr D.host.E : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero _))
  rw [h.deg, degFlat, hq, A.d_eq, placeRankTwoOne.rdK, Real.log_sqrt (Nat.cast_nonneg _), Formalism.BasicNotions.Host.rdE, Real.log_rpow h0,
    Nat.cast_natAbs, Int.cast_abs]
  ring
end GlobalTheory.ShFam.KitCheck
