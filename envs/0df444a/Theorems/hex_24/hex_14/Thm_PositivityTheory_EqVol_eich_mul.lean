-- Prove2me | Theorems.hex_24.hex_14.Thm_PositivityTheory_EqVol_eich_mul
-- name    : PositivityTheory.EqVol.eich_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:53:45.474839+00:00
-- url     : https://prove2.me/theorems/2414a02d-1673-515c-a69d-642e782e9074
-- title:
--   Eq Vol: eich mul
-- statement:
--   The Eq Vol construction uses the eich mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/CongCompactOpen.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/CongCompactOpen.lean#L15-L24

import Definitions.hex_70.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_LocGen
import Definitions.hex_d7.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_StrongApproximation_EichAlongSub
import Definitions.hex_04.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_StrongApproximation_PHypPairExists
import Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
import Definitions.hex_b7.hex_7d.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_CongCompactOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.SA

theorem PositivityTheory.EqVol.eich_mul {R : Type} [CommRing R] {N : ℕ} {σ : R →+* R} {J : Matrix (Fin N) (Fin N) R}
    (hσ : ∀ x, σ (σ x) = x) (hJ : Jᵀ = J.map σ) {e u u' : Fin N → R} (c c' : R) (he : hf σ J e e = 0)
    (hue : hf σ J u e = 0) (hue' : hf σ J u' e = 0) :
    eich σ J e u c * eich σ J e u' c' = eich σ J e (u + u') (c + c' - hf σ J u' u) := by sorry
