-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf.small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:54:56.962968+00:00
-- url     : https://prove2.me/submissions/269809db-fc31-4ad0-8053-10069cdca3b6

import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_8e.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfD
import Definitions.hex_cf.hex_11.Def_Lemmata_GeneralBFactTer_Imports
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_cpt_uniq
import Theorems.hex_4f.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_charB
import Theorems.hex_c2.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_cont_cpt
import Theorems.hex_d4.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_det_cpt
import Theorems.hex_d5.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_cont_ent
import Theorems.hex_30.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_oneF_mem
import Theorems.hex_d2.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_rmul_oneF
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter Set
open scoped ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable (X : Data E r) (x0 : Frame X.Ψ r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf
theorem _root_.solution (ho : IsOrth X x0) (hP : PropDisc X) {z0 : V (nd X)} (hz0 : z0 ∈ OmF X x0) :
    ∃ O : Set (V (nd X)), IsOpen O ∧ z0 ∈ O ∧
      ∀ z ∈ O ∩ OmF X x0, ∀ z' ∈ O ∩ OmF X x0, R X x0 z z' → z = z' := by
  obtain ⟨U, hU, U', hU', hfin⟩ := hP _ hz0 _ hz0
  have hc := cont_cpt X x0
  have hev : ∀ᶠ p in 𝓝 (z0, z0), cpt X x0 p.1 ∈ U ∧ cpt X x0 p.2 ∈ U' ∧
      ∀ δ ∈ {γ : GL (Fin r) E | γ ∈ X.Γ ∧ ∃ u ∈ U, ∃ u' ∈ U', ∃ b ∈ Bor X.Ψ r, lact γ u = rmul u' b},
        δ ≠ 1 → ∃ τ : X.Ψ, ∃ a c : Fin r, c < a ∧
          ((mat (cpt X x0 p.2) τ).adjugate * (δ : Matrix (Fin r) (Fin r) E).map τ.1 *
            mat (cpt X x0 p.1) τ) a c ≠ 0 := by
    refine Eventually.and ((hc.comp continuous_fst).continuousAt.preimage_mem_nhds hU)
      (Eventually.and ((hc.comp continuous_snd).continuousAt.preimage_mem_nhds hU') ((eventually_all_finite hfin).mpr ?_))
    intro δ hδ
    by_cases h1 : δ = 1
    · exact Eventually.of_forall fun _ h => absurd h1 h
    · have : ∃ τ : X.Ψ, ∃ a c : Fin r, c < a ∧
          ((mat (cpt X x0 z0) τ).adjugate * (δ : Matrix (Fin r) (Fin r) E).map τ.1 *
            mat (cpt X x0 z0) τ) a c ≠ 0 := by
        by_contra hall
        push Not at hall
        obtain ⟨b, hb, hbe⟩ := (charB δ (det_cpt X x0 hz0) (det_cpt X x0 hz0)).mpr hall
        exact h1 (X.Γ_free δ hδ.1 _ hz0 b hb hbe)
      obtain ⟨τ, a, c, hca, hne⟩ := this
      exact Filter.mem_of_superset ((isOpen_ne_fun (cont_ent X x0 δ τ a c) continuous_const).mem_nhds hne)
        fun p hp _ => ⟨τ, a, c, hca, hp⟩
  rw [nhds_prod_eq] at hev
  obtain ⟨t, ht, hts⟩ := Filter.mem_prod_self_iff.mp hev
  obtain ⟨O, hOt, hOo, hz0O⟩ := mem_nhds_iff.mp ht
  refine ⟨O, hOo, hz0O, fun z hz z' hz' hR => ?_⟩
  obtain ⟨δ, hδ, b, hb, h⟩ := hR
  obtain ⟨hu, hu', hall⟩ := hts (mk_mem_prod (hOt hz.1) (hOt hz'.1))
  by_cases h1 : δ = 1
  · subst h1
    rw [lact_one, ← ExtFPf.rmul_oneF X (cpt X x0 z)] at h
    exact cpt_uniq X ho (ExtFPf.oneF_mem X) hb h
  · obtain ⟨τ, a, c, hca, hne⟩ := hall δ ⟨hδ, _, hu, _, hu', b, hb, h⟩ h1
    exact absurd ((charB δ (det_cpt X x0 hz.2) (det_cpt X x0 hz'.2)).mp ⟨b, hb, h⟩ τ a c hca) hne
end ReciprocityTheory.ChartRestriction.G.AR.Up.FundSetPf
