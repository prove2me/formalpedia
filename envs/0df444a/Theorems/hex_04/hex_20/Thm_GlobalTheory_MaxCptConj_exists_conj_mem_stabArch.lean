-- Prove2me | Theorems.hex_04.hex_20.Thm_GlobalTheory_MaxCptConj_exists_conj_mem_stabArch
-- name    : GlobalTheory.MaxCptConj.exists_conj_mem_stabArch
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:21:52.771875+00:00
-- url     : https://prove2.me/theorems/04202ec2-4a9a-5d84-9abd-c92423b3665a
-- title:
--   Max Cpt Conj: exists conj mem stab Arch
-- statement:
--   The Max Cpt Conj construction uses the exists conj mem stab Arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactConjugate.lean#L139-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactConjugate.lean#L139-L186

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_c5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct
open GlobalTheory GlobalTheory.MaxCptConj
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.MaxCptConj.exists_conj_mem_stabArch (h : IsCMExt F E σ) {w : InfinitePlace F} {c : GL (Fin n) (w.Completion ⊗[F] E)}
    {ε : Fin n → Bool} (hε : Formalism.UG.cT (sigR _ σ) c.1 * JR w.Completion J * c.1 =
      Matrix.diagonal fun i => if ε i then 1 else -1) {K : Subgroup (GAd σ J)} (hK : IsCompact (K : Set (GAd σ J))) :
    ∃ a : GArch σ J w, ∀ k ∈ K, a * projArch σ J w k * a⁻¹ ∈ stabArch σ J w c := by sorry
