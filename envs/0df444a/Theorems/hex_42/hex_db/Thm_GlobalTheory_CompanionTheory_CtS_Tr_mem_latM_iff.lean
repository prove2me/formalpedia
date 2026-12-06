-- Prove2me | Theorems.hex_42.hex_db.Thm_GlobalTheory_CompanionTheory_CtS_Tr_mem_latM_iff
-- name    : GlobalTheory.CompanionTheory.CtS.Tr.mem_latM_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:28:28.329588+00:00
-- url     : https://prove2.me/theorems/42db3c7e-62b0-50a1-9314-9513709b25a7
-- title:
--   Tr: mem lat M iff
-- statement:
--   The Tr construction uses the mem lat M iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIndexEqDiagonal.lean#L148-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LatticeIndexEqDiagonal.lean#L148-L192

import Mathlib
import Definitions.hex_e7.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIntZero
import Definitions.hex_fa.hex_79.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ReadMod
import Definitions.hex_9b.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeIndexEqDiagonal
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS GlobalTheory.CompanionTheory.CtS
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CtS GlobalTheory.CompanionTheory.CtS.Tr
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)}

theorem GlobalTheory.CompanionTheory.CtS.Tr.mem_latM_iff {ϖ : w.adicCompletion E} (hϖ : IsUnifV E w ϖ) {a b i j : ℕ}
    {m : GL (Fin a) (w.adicCompletion E) × GL (Fin b) (w.adicCompletion E)}
    {k₁ p : GL (Fin a) (w.adicCompletion E)} {k₂ q : GL (Fin b) (w.adicCompletion E)}
    (hk₁ : k₁ ∈ GLint (Fin a) (Ov E w)) (hp : p ∈ GLint (Fin a) (Ov E w))
    (hk₂ : k₂ ∈ GLint (Fin b) (Ov E w)) (hq : q ∈ GLint (Fin b) (Ov E w))
    (e₁ : m.1.val = k₁.val * diagJ a ϖ i * p.val) (e₂ : m.2.val = k₂.val * diagJ b ϖ j * q.val)
    (X : Matrix (Fin a) (Fin b) (w.adicCompletion E)) :
    X ∈ latM ϖ m ↔ phi p q X ∈ latD ϖ a b i j := by sorry
