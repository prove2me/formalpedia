-- Prove2me | Theorems.hex_3a.hex_0e.Thm_GlobalTheory_Mem_Col2_LevFun_exists_equiv
-- name    : GlobalTheory.Mem.Col2.LevFun.exists_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T10:40:23.627797+00:00
-- url     : https://prove2.me/theorems/3a0e787e-c6c7-5eac-9d17-b5febf4ed684
-- title:
--   Lev Fun: exists equiv
-- statement:
--   The Lev Fun construction uses the exists equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTiedLevelChain.lean#L90-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChartTiedLevelChain.lean#L90-L150

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalLevelVectorLaws
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_32.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedLevelChain
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_95.hex_e6.Thm_GlobalTheory_ThetaAct_exists_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevFun
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)}
variable (hc : CMData F E) {n : ℕ} [NeZero n] {ST : Finset (HeightOneSpectrum (𝓞 E))} {π : 𝓞 E}

theorem GlobalTheory.Mem.Col2.LevFun.exists_equiv (h : BasePi ST π) (hP : P ∈ ST) (hov : IsOver v P) {T : ℕ} (hT : T.Prime)
    (hcard : Nat.card (𝓞 E ⧸ P.asIdeal) = T) (Λ : Submodule (intV E v) (Fin n → E ⊗[F] v.adicCompletion F))
    (hΛ : Λ = baseDualV hc n ST v) {M : Type} [AddCommGroup M] [Module (intV E v) M] (f : Λ →ₗ[intV E v] M) (hf : f ≠ 0)
    (hM : Nat.card M = T)
    (hL : ∀ x : Λ, x.1 ∈ latS (F := F) (v.adicCompletion F) (intV E v) (baseLb E n ST) → f x = 0)
    (hπ : ∀ (t t' : Λ), (t' : Fin n → E ⊗[F] v.adicCompletion F) = (fun a => inclE (F := F) (v.adicCompletion F) (π : E) * (t : Fin n → E ⊗[F] v.adicCompletion F) a) → f t' = 0) :
    ∃ e : M ≃+ (𝓞 E ⧸ P.asIdeal), ∀ (t : Λ) (hm : inclE (F := F) (v.adicCompletion F) (star (π : E)) * t.1 (lastIdx n) ∈ intV E v),
      e (f t) = rll_rho v P ⟨_, hm⟩ := by sorry
