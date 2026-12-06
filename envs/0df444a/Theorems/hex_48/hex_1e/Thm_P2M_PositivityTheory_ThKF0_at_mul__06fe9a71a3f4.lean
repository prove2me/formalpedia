-- Prove2me | Theorems.hex_48.hex_1e.Thm_P2M_PositivityTheory_ThKF0_at_mul__06fe9a71a3f4
-- name    : P2M_PositivityTheory_ThKF0_at_mul__06fe9a71a3f4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:13:58.605818+00:00
-- url     : https://prove2.me/theorems/481ee7f6-5108-5022-9ba3-0fff67a2ef9c
-- title:
--   P2 M Positivity Theory Th KF0 at mul  06fe9a71a3f4: P2 M Positivity Theory Th KF0 at mul  06fe9a71a3f4
-- statement:
--   The P2 M Positivity Theory Th KF0 at mul  06fe9a71a3f4 construction uses the P2 M Positivity Theory Th KF0 at mul  06fe9a71a3f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ExistsRelationAdaptedVector.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ExistsRelationAdaptedVector.lean#L79-L80

import Definitions.hex_6c.hex_52.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CartanPos
import Definitions.hex_8f.hex_6e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsGaussBox
import Definitions.hex_da.hex_88.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsRelationAdaptedVector
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt Lib
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d d₁ r s r' s' i₀ i₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {W₁ : Spc F E d₁} {B : Base F E} {H : Plane E d d₁}

theorem P2M_PositivityTheory_ThKF0_at_mul__06fe9a71a3f4 {α β γ : Type} [Fintype β] {u : Matrix α β (AE F E)} (hu : At (evI F) u) (N : Matrix β γ (AE F E)) :
    At (evI F) (u * N) := by sorry

alias «PositivityTheory».«ThKF0».«at_mul'» := P2M_PositivityTheory_ThKF0_at_mul__06fe9a71a3f4
