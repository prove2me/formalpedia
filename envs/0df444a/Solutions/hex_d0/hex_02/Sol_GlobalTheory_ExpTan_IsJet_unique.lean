-- Prove2me | solution 1 for GlobalTheory.ExpTan.IsJet.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:49:42.8613+00:00
-- url     : https://prove2.me/submissions/5996a1e9-0ac0-4244-8d69-4313fde4e166

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_48.hex_af.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRepresents
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsDerivAtOfSurjective
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtExponentialDerivativeBijectiveTangent
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_dc.hex_ae.Thm_GlobalTheory_HolHom_isDerivAt0_iff
import Theorems.hex_40.hex_50.Thm_GlobalTheory_TangentOrigin_spMap_fst_surjective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpTan
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HolHom GlobalTheory.TorusModel GlobalTheory.ArcQ
variable {D : DegPre ℂ} {y : Sp ℂ ⟶ Sp ℂ} {g : ℕ}
namespace GlobalTheory.ExpTan
namespace IsJet
theorem _root_.solution {ex : (Fin g → ℂ) → GtPt D (Over.mk y)} {ν ν' : GtPt D (epsR ℂ)} {w : Fin g → ℂ}
    (h : IsJet ex ν w) (h' : IsJet ex ν' w) : ν = ν' := by
  obtain ⟨b, s, _, _, _⟩ := ν
  obtain ⟨b', s', _, _, _⟩ := ν'
  obtain rfl : b = b' := Over.OverMorphism.ext
    (((isDerivAt0_iff _ _ _).1 h.1).unique ((isDerivAt0_iff _ _ _).1 h'.1))
  have hs : ∀ χ j, (s χ).s j = (s' χ).s j := fun χ j => unit_ext fun p hp => by
    have hp' : ∀ q : Sp (DualNumber ℂ), q = p := fun q => by
      obtain ⟨q, rfl⟩ := TangentOrigin.spMap_fst_surjective q
      obtain ⟨p, rfl⟩ := TangentOrigin.spMap_fst_surjective p
      exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum ℂ) _ _)
    have hj : ⊤ ≤ 𝟙 (Sp (DualNumber ℂ)) ⁻¹ᵁ LB.wchart D.P.L (DegPre.gtφT D (epsR ℂ) b χ) j := fun q _ => (hp' q).symm ▸ hp
    refine Units.ext ((toStkA_valR (A := DualNumber ℂ) (𝟙 _) _ p hj _).symm.trans (Eq.trans ?_
      (toStkA_valR (A := DualNumber ℂ) (𝟙 _) _ p hj _)))
    exact congrArg _ ((h.2 χ j hj).trans (h'.2 χ j hj).symm)
  obtain rfl : s = s' := funext fun χ => congrArg LB.Gen.mk (funext (hs χ))
  rfl
end IsJet
end GlobalTheory.ExpTan
