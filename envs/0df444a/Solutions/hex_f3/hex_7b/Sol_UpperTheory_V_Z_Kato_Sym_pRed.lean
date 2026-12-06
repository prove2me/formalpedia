-- Prove2me | solution 1 for UpperTheory.V.Z.Kato.Sym.pRed
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:49:25.742336+00:00
-- url     : https://prove2.me/submissions/899fc08d-5008-4676-8aee-5a66d2435d5a

import Definitions.hex_ff.hex_df.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SymExOf
import Definitions.hex_c7.hex_7c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_ExistsAlgebraicClosureLift
import Definitions.hex_1f.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CastVal
import Definitions.hex_52.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_SiegelAdmissibleToRat
import Definitions.hex_aa.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_CycSpecAlt
import Definitions.hex_95.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_Square
import Definitions.hex_9f.hex_27.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SymmetricPowerSymbols_PRed
import Theorems.hex_9c.hex_95.Thm_UpperTheory_V_Z_Kato_Sym_admB
import Theorems.hex_60.hex_63.Thm_UpperTheory_V_Z_Kato_Sym_cmp
import Theorems.hex_6d.hex_83.Thm_UpperTheory_V_Z_Kato_Sym_redB
import Theorems.hex_43.hex_73.Thm_UpperTheory_V_Z_Kato_Sym_rowB
import Theorems.hex_57.hex_b9.Thm_UpperTheory_V_Z_Kato_Sym_sgB
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Matrix
open GlobalTheory.KZ GlobalTheory.K4
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.Sym
theorem solution : PRed := by
  unfold PRed
  intro Ω _ _ _ ε X k m c d M hk hm hc hd hc6 hd6 hLv t' t w' w hsec' hsec hsym' hsym
  obtain ⟨hM, hcM, hdM⟩ := hLv
  have hkm : 0 < k * m := Nat.mul_pos hk hm
  obtain ⟨hAslR, hAgal, -⟩ := admB Ω ε X
  obtain ⟨hgrM, hokM, -⟩ := rowB Ω M hM
  obtain ⟨hred, hredmv⟩ := redB Ω ε X k m hk hm
  have hinvM : ∀ (s : Gal(Ω/ℚ)) (x : Row M), gr M s (gr M s⁻¹ x) = x := by
    intro s x
    rw [← (hgrM s s⁻¹ x).1, mul_inv_cancel, (hgrM 1 1 x).2]
  have sgc := sgB Ω ε X c M hc hc6 hM hcM
  have sgd := sgB Ω ε X d M hd hd6 hM hdM
  obtain ⟨a, hcob, ha⟩ := cmp Ω ε X m M hm hM (sg X c M) (sg X d M)
    (fun x y => Pt.red k m (t' (sg X c M x) (sg X d M y)))
    (fun x y => t (sg X c M x) (sg X d M y)) w' w
    (fun x y h => by
      obtain ⟨hx0, hy0, -⟩ := hokM x y h
      exact ⟨hred _ _ _ (hsec' _ _ (sgc x hx0).1 (sgd y hy0).1).1,
        (hsec _ _ (sgc x hx0).1 (sgd y hy0).1).1⟩)
    (fun s x y h => by
      have h1 : Ok (gr M s⁻¹ x) (gr M s⁻¹ y) := (hokM x y h).2.2.1 s⁻¹
      obtain ⟨hx1, hy1, -⟩ := hokM _ _ h1
      obtain ⟨hx0, hy0, -⟩ := hokM x y h
      have ex : X.gal s (sg X c M (gr M s⁻¹ x)) = sg X c M x := by
        rw [(sgc _ hx1).2.2.1 s, hinvM]
      have ey : X.gal s (sg X d M (gr M s⁻¹ y)) = sg X d M y := by
        rw [(sgd _ hy1).2.2.1 s, hinvM]
      refine ⟨ex, ey, ?_, (hsym s x y h).2⟩
      refine hredmv (X.gal s) s (hAgal s) _ _ _ _
        (hsec' _ _ (sgc _ hx1).1 (sgd _ hy1).1).1 ?_ _ (hsym' s x y h).2
      rw [ex, ey]
      exact (hsec' _ _ (sgc x hx0).1 (sgd y hy0).1).1)
  refine ⟨a, fun x y h => ⟨(ha x y h).1, fun γ => ?_⟩, hcob⟩
  obtain ⟨hx0, hy0, -⟩ := hokM x y h
  have h1 : Ok (rt x γ) (rt y γ) := (hokM x y h).2.2.2 γ
  obtain ⟨hx1, hy1, -⟩ := hokM _ _ h1
  have hT : Mv X m (slR X (ofSL γ)) 1 (t (sg X c M x) (sg X d M y))
      (t (sg X c M (rt x γ)) (sg X d M (rt y γ))) 1 := by
    have e := (hsec _ _ (sgc x hx0).1 (sgd y hy0).1).2 γ
    rwa [(sgc x hx0).2.1 γ, (sgd y hy0).2.1 γ] at e
  have hR : Mv X m (slR X (ofSL γ)) 1 (Pt.red k m (t' (sg X c M x) (sg X d M y)))
      (Pt.red k m (t' (sg X c M (rt x γ)) (sg X d M (rt y γ)))) 1 := by
    have e := (hsec' _ _ (sgc x hx0).1 (sgd y hy0).1).2 γ
    rw [(sgc x hx0).2.1 γ, (sgd y hy0).2.1 γ] at e
    refine hredmv _ 1 (hAslR _) _ _ _ _ (hsec' _ _ (sgc x hx0).1 (sgd y hy0).1).1 ?_ _ e
    have e1 : slR X (ofSL γ) (sg X c M x) = sg X c M (rt x γ) := (sgc x hx0).2.1 γ
    have e2 : slR X (ofSL γ) (sg X d M y) = sg X d M (rt y γ) := (sgd y hy0).2.1 γ
    rw [e1, e2]
    exact (hsec' _ _ (sgc _ hx1).1 (sgd _ hy1).1).1
  exact (ha x y h).2 (slR X (ofSL γ)) (rt x γ) (rt y γ) (hAslR _) h1
    ((sgc x hx0).2.1 γ) ((sgd y hy0).2.1 γ) hR hT
