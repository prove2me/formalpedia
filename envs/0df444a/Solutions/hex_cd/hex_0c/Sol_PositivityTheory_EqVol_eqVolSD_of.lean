-- Prove2me | solution 1 for PositivityTheory.EqVol.eqVolSD_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:47:03.548477+00:00
-- url     : https://prove2.me/submissions/eb7f7eaa-4ae0-40c6-bf76-7ef6dc199118

import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_1c.hex_82.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_SameUpToScalars
import Definitions.hex_1b.hex_4e.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_EqVolSDOf
import Theorems.hex_4e.hex_d0.Thm_GlobalTheory_selfDual_lattices_one_genus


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
open Matrix NumberField IsDedekindDomain MeasureTheory GlobalTheory.CompanionTheory.Ar.Cmp ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst
  ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
namespace PositivityTheory.EqVol
theorem _root_.solution (hL : GlobalTheory.Published.Landherr) (hH : GlobalTheory.Published.HasseNormSt) (h0 : EqVolFD) (h1 : Isotropic)
    (h2 : DualTransport) (h3 : LocalToAdelic) : EqVolSD := by
  intro E _ _ _ _ r X X' L L' 𝔞 hΨ hp hr hp0 hpr hL₁ hL₂ hSD h𝔞 hN hO hO'
  obtain ⟨P, hP, hPG⟩ := (GlobalTheory.selfDual_lattices_one_genus X.Gm_herm X'.Gm_herm X.Gm_det X'.Gm_det hL₁ hL₂ hSD).2.2
    hL hH (X.Ψ : Set (E →+* ℂ))
    (fun τ => by
      by_cases h : τ ∈ X.Ψ
      · exact Or.inl h
      · exact Or.inr (by_contra fun h' => h ((X.cmType τ).2 h')))
    (fun τ hτ => ⟨X.p0, X.signature ⟨τ, hτ⟩, hp ▸ X'.signature ⟨τ, hΨ ▸ hτ⟩⟩)
  let a : GL (Fin r) E := Matrix.GeneralLinearGroup.mkOfDetNeZero P hP
  have ha : (a : Matrix (Fin r) (Fin r) E)ᵀ * X.Gm * (a : Matrix (Fin r) (Fin r) E).map (ccH E) = X'.Gm := hPG.symm
  obtain ⟨aL', haL', hmap, t1, t2⟩ := h2 E r X.Gm X'.Gm a L' ha hL₂
  have hSD' : SDPair X.Gm aL' X.Gm L := by
    rcases hSD with ⟨s, s'⟩ | ⟨ξ, e1, e2, s, s'⟩
    · exact Or.inl ⟨t1 s', s⟩
    · exact Or.inr ⟨ξ, e1, e2, t2 ξ s', s⟩
  have hg := h3 E r X.Gm L aL' hL₁ haL'
    ((GlobalTheory.selfDual_lattices_one_genus X.Gm_herm X.Gm_herm X.Gm_det X.Gm_det haL' hL₁ hSD').2.1 rfl)
  exact h0 E r X X' a L L' aL' 𝔞 hΨ hp ha (h1 E r X hr hp0 hpr) hL₁ hL₂ haL' hmap hg h𝔞 hN hO hO'
end PositivityTheory.EqVol
