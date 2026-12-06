-- Prove2me | Theorems.hex_00.hex_9a.Thm_GlobalTheory_LevelHecke_DualConj_dual_conj_primes
-- name    : GlobalTheory.LevelHecke.DualConj.dual_conj_primes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:31:09.626742+00:00
-- url     : https://prove2.me/theorems/009a149a-0b81-595e-97e9-2767a6ff82cd
-- title:
--   Dual Conj: dual conj primes
-- statement:
--   The Dual Conj construction uses the dual conj primes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DualLatticeBidual.lean#L157-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DualLatticeBidual.lean#L157-L168

import Mathlib
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_19.hex_a6.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocGlob
import Definitions.hex_86.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualLatticeBidual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix GlobalTheory.LevelHecke
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke GlobalTheory.LevelHecke.DualConj
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.LevelHecke.DualConj.dual_conj_primes : ∀ (E : Type) [Field E] [NumberField E] (σ : E →+* E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (P Q : Ideal (𝓞 E)) [P.IsPrime] [Q.IsPrime], (∀ x, σ (σ x) = x) → IsUnit J.det → cT σ J = J → (∀ a b : 𝓞 E, (b : E) = σ (a : E) → (a ∈ Q ↔ b ∈ P)) → ∀ M N : Submodule (𝓞 E) (Fin n → E), Submodule.IsLattice E M → Submodule.IsLattice E N → (Formalism.HermitianLatticesTheory.localization₂ P M = Formalism.HermitianLatticesTheory.localization₂ P N → Formalism.HermitianLatticesTheory.localization₂ Q (dualL σ J M) = Formalism.HermitianLatticesTheory.localization₂ Q (dualL σ J N)) ∧ (Formalism.HermitianLatticesTheory.localization₂ P (dualL σ J M) = Formalism.HermitianLatticesTheory.localization₂ P (dualL σ J N) → Formalism.HermitianLatticesTheory.localization₂ Q M = Formalism.HermitianLatticesTheory.localization₂ Q N) ∧ ∀ γ : GL (Fin n) E, γ ∈ UJ σ J → Submodule.IsLattice E (mulLat γ.1 M) ∧ dualL σ J (mulLat γ.1 M) = mulLat γ.1 (dualL σ J M) := by sorry
