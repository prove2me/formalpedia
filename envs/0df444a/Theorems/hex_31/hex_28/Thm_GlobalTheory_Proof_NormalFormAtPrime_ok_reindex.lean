-- Prove2me | Theorems.hex_31.hex_28.Thm_GlobalTheory_Proof_NormalFormAtPrime_ok_reindex
-- name    : GlobalTheory.Proof.NormalFormAtPrime.ok_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:22:15.699309+00:00
-- url     : https://prove2.me/theorems/3128a46d-3ef8-5464-a9d0-2f2f64a3d79b
-- title:
--   Normal Form At Prime: ok reindex
-- statement:
--   The Normal Form At Prime construction uses the ok reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalFormAtPrime.lean#L205-L257
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormalFormAtPrime.lean#L205-L257

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_a3.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SandwichNormalForm
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.NormalFormAtPrime
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable (Ch : Chars X Pr R.m) (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S)
variable {Ch sel mu}

theorem GlobalTheory.Proof.NormalFormAtPrime.ok_reindex {cst : LocCst X (rowSG Pr sel mu)} {L L' : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m}
    {m2 : ℕ} (H : L'.Ok Ch sel mu cst G m2) (e : ∀ j, L.β j ≃ L'.β j) (hG : ∀ j (b : L.β j), L'.levG j (e j b) = L.levG j b) :
    ChIdx.Ok Ch sel mu cst { L with h := fun j b => L'.h j (e j b), levQ := fun j b => L'.levQ j (e j b) } G m2 := by sorry
