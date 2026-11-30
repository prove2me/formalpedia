-- Prove2me | solution 1 for GlobalTheory.EisM.AtkinLehner.alHecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:39:38.073211+00:00
-- url     : https://prove2.me/submissions/5bec8f0c-970a-4a6b-bee0-69579a46dfaf

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_bb.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_QExpansionHeckeUEqSumSlash
import Definitions.hex_2d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoeffHeckeTOperatorQExpansionSlashSum
import Definitions.hex_35.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashIntMatrixPosDetProperties
import Definitions.hex_a8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterSlashSumIndepReps
import Definitions.hex_7f.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftGamma0CosetDecompositionHeckeRepTOperator
import Definitions.hex_74.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeULeftRepresentativesLevelChange
import Definitions.hex_03.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerIntertwinesHeckeOperators
import Theorems.hex_d4.hex_57.Thm_GlobalTheory_EisM_AtkinLehner_alConj_mem
import Theorems.hex_42.hex_d4.Thm_GlobalTheory_EisM_AtkinLehner_alConjInv_mem
import Theorems.hex_33.hex_df.Thm_GlobalTheory_EisM_AtkinLehner_alConj_det
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_EisM_AtkinLehner_alConjInv_det
import Theorems.hex_5c.hex_8b.Thm_GlobalTheory_EisM_AtkinLehner_alConj_00_l
import Theorems.hex_a3.hex_8e.Thm_GlobalTheory_EisM_AtkinLehner_alConjInv_00_l
import Theorems.hex_34.hex_6d.Thm_GlobalTheory_EisM_AtkinLehner_slz_alQ_hsum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_bd.hex_09.Thm_GlobalTheory_EisM_Uo_qs_sum_slz
import Theorems.hex_30.hex_6a.Thm_GlobalTheory_EisM_lRep_DT_repT
import Theorems.hex_70.hex_64.Thm_GlobalTheory_EisM_qs_To_hsum
import Theorems.hex_fc.hex_71.Thm_GlobalTheory_EisM_zrepU
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
open GlobalTheory GlobalTheory.EisM GlobalTheory.EisM.AtkinLehner
namespace GlobalTheory.EisM.AtkinLehner
theorem _root_.solution : ∀ (k N l : ℕ) (χ : DirichletCharacter ℂ N) (a a' : ℕ → ℂ) (a₀ b₀ c₀ d₀ : ℤ), N * a₀ * d₀ - l * b₀ * c₀ = 1 → 1 ≤ k → 0 < N → l.Prime → ¬ l ∣ N → MF k (N * l) (ch χ) a → MF k (N * l) (ch χ⁻¹) a' → qs a' = slz k !![(N : ℤ) * a₀, b₀; N * l * c₀, N * d₀] (qs a) → (∀ q : ℕ, q.Prime → ¬ q ∣ N * l → slz k !![(N : ℤ) * a₀, b₀; N * l * c₀, N * d₀] (qs (To k (ch χ q) q a)) = (ch χ q : ℂ) • qs (To k (ch χ⁻¹ q) q a')) ∧ slz k !![(N : ℤ) * a₀, b₀; N * l * c₀, N * d₀] (qs (Uo l a)) = (ch χ l : ℂ) • qs (Uo l a') := by
  intro k N l χ a a' a₀ b₀ c₀ d₀ h hk hN hl hlN ha ha' hqs
  have hl0 : 0 < l := hl.pos
  have hQ : !![(N : ℤ) * a₀, b₀; N * l * c₀, N * d₀] = alQ N l a₀ b₀ c₀ d₀ := rfl
  rw [hQ] at hqs ⊢
  have hinv : Inv k (N * l) (ch χ⁻¹) (qs a') := ha'.2
  have hφT : ∀ q : ℕ, ∀ δ ∈ DT (N * l) q, alConj N l a₀ b₀ c₀ d₀ δ ∈ DT (N * l) q := fun q δ hδ =>
    ⟨by rw [alConj_det h hN hl0 δ hδ.2]; exact hδ.1, alConj_mem δ⟩
  have hψT : ∀ q : ℕ, ∀ δ ∈ DT (N * l) q, alConjInv N l a₀ b₀ c₀ d₀ δ ∈ DT (N * l) q := fun q δ hδ =>
    ⟨by rw [alConjInv_det h hN hl0 δ hδ.2]; exact hδ.1, alConjInv_mem δ⟩
  constructor
  · intro q hq hqNl
    have hqN : ¬ q ∣ N := fun hd => hqNl (dvd_mul_of_dvd_left hd l)
    have hcop : q.Coprime N := (Nat.Prime.coprime_iff_not_dvd hq).2 hqN
    rw [(qs_To_hsum k q (ch χ) a hk hq.pos (by simp [ch]) ha.1).2,
      (qs_To_hsum k q (ch χ⁻¹) a' hk hq.pos (by simp [ch]) ha'.1).2]
    exact slz_alQ_hsum k χ h hk hN hl0 (DT (N * l) q) q hq.pos hcop (fun δ hδ => ⟨hδ.1, hδ.2⟩) (hφT q) (hψT q)
      (repT q) (lRep_DT_repT (N * l) q hq hqNl) (qs a) (qs a') hqs hinv
  · have hcop : l.Coprime N := (Nat.Prime.coprime_iff_not_dvd hl).2 hlN
    have hU : ∀ (ε : DirichletCharacter ℂ N) (b : ℕ → ℂ), PolyB b → qs (Uo l b) = hsum k (ch ε) (repU l) (qs b) := by
      intro ε b hb
      funext τ
      rw [(Uo_qs_sum_slz k l b hk hl0 hb).2 τ]
      simp [hsum, repU, ch]
    rw [hU χ a ha.1, hU χ⁻¹ a' ha'.1]
    have hφU : ∀ δ ∈ DU (N * l) l, alConj N l a₀ b₀ c₀ d₀ δ ∈ DU (N * l) l := fun δ hδ =>
      ⟨by rw [alConj_det h hN hl0 δ hδ.2.1]; exact hδ.1, alConj_mem δ, fun hd => hδ.2.2 (by
        have := dvd_sub hd (alConj_00_l h δ); simpa using this)⟩
    have hψU : ∀ δ ∈ DU (N * l) l, alConjInv N l a₀ b₀ c₀ d₀ δ ∈ DU (N * l) l := fun δ hδ =>
      ⟨by rw [alConjInv_det h hN hl0 δ hδ.2.1]; exact hδ.1, alConjInv_mem δ, fun hd => hδ.2.2 (by
        have := dvd_sub hd (alConjInv_00_l h δ); simpa using this)⟩
    exact slz_alQ_hsum k χ h hk hN hl0 (DU (N * l) l) l hl0 hcop (fun δ hδ => ⟨hδ.1, hδ.2.1⟩) hφU hψU
      (repU l) ((zrepU (N * l) l hl).1 (dvd_mul_left l N)) (qs a) (qs a') hqs hinv
end GlobalTheory.EisM.AtkinLehner
