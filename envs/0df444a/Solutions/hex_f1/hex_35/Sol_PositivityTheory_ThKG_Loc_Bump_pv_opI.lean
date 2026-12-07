-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.pv_opI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:09.834492+00:00
-- url     : https://prove2.me/submissions/e954b693-3457-4455-b4d3-9f984b72786e

import Definitions.hex_3b.hex_22.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchHeisOf
import Definitions.hex_e5.hex_5b.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_RationalWeightSuccMulInvNorm
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_01.hex_56.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_HeisenbergActionAddOfOrthogonal
import Theorems.hex_82.hex_ee.Thm_PositivityTheory_ThKG_Loc_Bump_om_sch
import Theorems.hex_43.hex_45.Thm_PositivityTheory_ThKG_Loc_Bump_pv_act
import Theorems.hex_ce.hex_99.Thm_PositivityTheory_ThKG_Loc_Bump_one_at
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_87.hex_a3.Thm_PositivityTheory_ThKG_Loc_Bump_archHeis_of
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKCT PositivityTheory.ThKCT.Fr PositivityTheory.ThKF
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution (hA : ArchOp) {M : Model σ X W} {χX χW om r s r' s'} (hP : IsPair B M χX χW om r s r' s') {u} (hu : At (evI F) u)
    {k} (hk : k ∈ UAt σ X (evI F)) (f) :
    PV M (opI (fun Φ => M.co.rho B.ψ u (om (k, 1) Φ)) f) = M.co.rho B.ψ u (om (k, 1) (PV M f)) := by
  obtain ⟨T, hT, -⟩ := hA F E σ B n d X W M χX χW om r s r' s' hP k hk 1 (one_at (J := W.J) W)
  obtain ⟨f₂, h₂⟩ := (archHeis_of F E σ B n d X W M hP.base).2 u hu (T f)
  have h : ∃ f₁ : SInf F _, Acts (evI F) (fun Φ => M.co.rho B.ψ u (om (k, 1) Φ)) f f₁ := ⟨f₂, fun q hq => by
    have e := hT.2 f q hq
    beta_reduce
    rw [e]
    exact h₂ q ⟨hq.1, e ▸ om_sch hP _ hq.2⟩⟩
  rw [opI, dif_pos h]
  exact (pv_act hP.good h.choose_spec).symm
end PositivityTheory.ThKG.Loc.Bump
