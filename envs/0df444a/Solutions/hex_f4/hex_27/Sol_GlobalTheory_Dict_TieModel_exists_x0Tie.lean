-- Prove2me | solution 1 for GlobalTheory.Dict.TieModel.exists_x0Tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:01:28.783736+00:00
-- url     : https://prove2.me/submissions/107c3635-d9ee-41e1-b0d7-b7f1fb33389a

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_2b.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_CoeffCongFactor
import Theorems.hex_bb.hex_c7.Thm_GlobalTheory_Dict_TieModel_span_of_map
import Theorems.hex_70.hex_5a.Thm_GlobalTheory_Dict_TieModel_exists_cong
import Theorems.hex_67.hex_ce.Thm_GlobalTheory_SW_Lev_cong_iff
import Theorems.hex_c5.hex_0b.Thm_GlobalTheory_SW_Lev_cong_symm
import Theorems.hex_2d.hex_cd.Thm_GlobalTheory_SW_Lev_le_loc
import Theorems.hex_23.hex_78.Thm_GlobalTheory_SW_Lev_loc_loc
import Theorems.hex_30.hex_b0.Thm_GlobalTheory_SW_Lev_loc_mono
import Theorems.hex_85.hex_50.Thm_GlobalTheory_SW_Lev_smul_map_mem
import Theorems.hex_43.hex_75.Thm_GlobalTheory_SW_Lev_span_lats
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero



set_option autoImplicit false
open NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open GlobalTheory.SW.Lev
open Formalism.L2.Pj
open scoped Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.TieModel
noncomputable section
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E] {r n : ℕ} {X : Data E r}
variable {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.Dict.TieModel
theorem _root_.solution (d : DeltaDat Xo c n) (hpd : Nat.Coprime d.pd l.M) {X : Data E (Dw.p + Dw.q)}
    (D : SW.Level X) (hm : D.𝔪 ≤ Mfr l) (hn : Dw.p + Dw.q ≤ n) {L : Lt E (Dw.p + Dw.q)} (hL : L ∈ D.lats)
    {δ : Dw.La →ₗ[𝓞 E] (Fin (Dw.p + Dw.q) → E)} (hδ : ∀ a, δ a ∈ L) (hon : L ≤ LinearMap.range δ ⊔ Mfr l • L)
    (rk : Bool) : ∃ x0, IsBaseClassLevelAdapted d D hn x0 δ ∧ AdmX (l := l) rk x0 := by
  have := Dw.fin
  have := Dw.proj
  obtain ⟨s, hs, hLΛ, hΛL⟩ := hL.2
  have mono {t : 𝓞 E} (ht : IsCoprime (Ideal.span {t}) D.𝔪) : IsCoprime (Ideal.span {t}) (Mfr l) := by
    obtain ⟨a, m, hm', e⟩ := cop_iff.1 ht
    exact cop_iff.2 ⟨a, m, hm hm', e⟩
  have hsb := mono hs.of_mul_right_left
  have hp : IsCoprime (Ideal.span {(d.pd : 𝓞 E)}) (Mfr l) := by
    obtain ⟨a, b, e⟩ := (Nat.isCoprime_iff_coprime.2 hpd).map (Int.castRingHom (𝓞 E))
    exact cop_iff.2 ⟨a, _, Ideal.mul_mem_left _ b (m_mem l), by simpa using e⟩
  have l1 : loc (Mfr l) (Mfr l • X.Λ) ≤ loc (Mfr l) (Mfr l • L) := fun v ⟨t, ht, hv⟩ =>
    loc_loc ht ⟨s, hsb, smul_map_mem LinearMap.id hΛL hv⟩
  have l2 : Mfr l • L ≤ loc (Mfr l) (Mfr l • X.Λ) := fun v hv => ⟨s, hsb, smul_map_mem LinearMap.id hLΛ hv⟩
  have hx (i) : ∃ a : Dw.La, Cong X (Mfr l) (d.pd • δ a) (D.β i) := by
    obtain ⟨u, hu, e⟩ := exists_cong (N := LinearMap.range ((d.pd : 𝓞 E) • δ)) (le_loc _ (D.β_mem i))
      (loc_loc (cop_mul hp hsb) (le_loc _ (by
        obtain ⟨_, ⟨a, rfl⟩, w, hw, e⟩ := Submodule.mem_sup.1 (hon (hΛL _ (D.β_mem i)))
        rw [mul_smul, ← e, smul_add]
        exact Submodule.add_mem_sup ⟨a, rfl⟩ (Submodule.smul_mem _ _ (l2 hw)))))
    obtain ⟨a, rfl⟩ := hu
    exact ⟨a, by simpa [Nat.cast_smul_eq_nsmul] using cong_symm e⟩
  choose a ha using hx
  refine ⟨fun k => if h : (k : ℕ) < Dw.p + Dw.q then a ⟨k, h⟩ else 0, ⟨fun i => by simpa using ha i,
    fun k hk => by simp [not_lt.2 hk]⟩, ?_⟩
  refine span_of_map Dw.rank hL.1.1 (span_lats hL) hδ hon fun v hv => ?_
  refine loc_loc hsb (SetLike.le_def.1 (D.β_span.trans (sup_le (Submodule.span_le.2 ?_) ?_)) (hLΛ v hv))
  · rintro _ ⟨i, rfl⟩
    rw [← sub_add_cancel (D.β i) (d.pd • δ (a i))]
    refine add_mem (loc_mono le_sup_right (l1 (cong_iff.1 (cong_symm (ha i)))))
      (le_loc _ (Submodule.mem_sup_left (nsmul_mem (Submodule.mem_map_of_mem (Submodule.subset_span ?_)) _)))
    exact ⟨Fin.castLE hn i, Or.inr i.2, by simp⟩
  · exact (Submodule.smul_mono hm le_rfl).trans ((le_loc _).trans (l1.trans (loc_mono le_sup_right)))
end GlobalTheory.Dict.TieModel
