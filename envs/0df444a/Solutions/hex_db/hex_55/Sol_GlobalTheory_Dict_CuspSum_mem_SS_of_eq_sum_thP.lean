-- Prove2me | solution 1 for GlobalTheory.Dict.CuspSum.mem_SS_of_eq_sum_thP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:25:40.85343+00:00
-- url     : https://prove2.me/submissions/637b7363-7384-4862-bc3e-5583c5d511df

import Mathlib
import Definitions.hex_02.hex_09.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_DatEqZero
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_6f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsExpansionOfRowHighest
import Definitions.hex_c1.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MemSSOfEqSumThP
import Theorems.hex_c6.hex_a6.Thm_GlobalTheory_Dict_CuspAny_mem_SS_of_eq_sum_thFr
import Theorems.hex_84.hex_89.Thm_GlobalTheory_Dict_CuspClass_not_isIso_of_definite
import Theorems.hex_bf.hex_38.Thm_GlobalTheory_SW_CharLink_harmonicTheta_eq_sum_thetaCharacteristic
import Theorems.hex_22.hex_15.Thm_GlobalTheory_ThFr_mem_SS_of_eq_sum_thFr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj GlobalTheory.Dict GlobalTheory.ClsVal
open scoped Classical
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.CuspSum
namespace GlobalTheory.Dict.CuspSum
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ (k : X.Ψ → Fin q0 → ℕ) (k' : X.Ψ → Fin X.p0 → ℕ), ((∃ τ, ∃ i : Fin q0, i.val + 1 = q0 ∧ 1 ≤ k τ i) ∨ q0 = 0) → ∀ (J : Type) [Fintype J] (φ : J → TF n g) (P : J → Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)), (∀ j, IsSB (φ j)) → (∀ j, P j ∈ Harm.rowHighest ℂ k k') → ∀ Q : Frame X.Ψ r → ℂ, (∀ x ∈ X.dom, Q x = ∑ j, thP X hr bas idx (φ j) (P j) x) → (∀ ga ∈ X.Γ, ∀ x ∈ X.dom, Q (lact ga x) = X.χ (wtOf X hr k k' n) ga * Q x) → Q ∈ X.SS (wtOf X hr k k' n) := by
  intro E _ _ _ r X g q0 hr bas idx n hs hn k k' hk J _ φ P hφ hP Q hQ hΓ
  choose m a b t h using fun j =>
    (GlobalTheory.SW.CharLink.harmonicTheta_eq_sum_thetaCharacteristic E r X g q0 hr bas idx n hs hn).2 (φ j) (hφ j)
  have hQ' : ∀ x ∈ X.dom, Q x = ∑ p ∈ (Finset.univ : Finset (Σ j : J, Fin (m j))), t p.1 p.2 *
      thFr X hr bas idx n (fun k i => (a p.1 p.2 k i : ℝ)) (fun k i => (b p.1 p.2 k i : ℝ)) (P p.1) x := by
    intro x hx
    rw [hQ x hx, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun j _ => h j (P j) x hx
  rcases hk with ⟨τ, hτ⟩ | h0
  · exact CuspAny.mem_SS_of_eq_sum_thFr idx hr _ _ _ _ hs hn ⟨τ, Or.inl hτ⟩ (fun p _ => hP p.1) hQ' hΓ
  · exact ThFr.mem_SS_of_eq_sum_thFr idx hr _ _ _ _ hs hn
      (Or.inr (CuspClass.not_isIso_of_definite X (by omega))) (fun p _ => hP p.1) hQ' hΓ
end GlobalTheory.Dict.CuspSum
