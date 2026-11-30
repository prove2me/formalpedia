-- Prove2me | Theorems.hex_32.hex_ed.Thm_GlobalTheory_CompanionTheory_TowFlat_cn_nat
-- name    : GlobalTheory.CompanionTheory.TowFlat.cn_nat
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:51:17.583102+00:00
-- url     : https://prove2.me/theorems/32ed8529-354d-5d8a-80c3-33889f9ef285
-- title:
--   Tow Flat: cn nat
-- statement:
--   The Tow Flat construction uses the cn nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MkOfMemB.lean#L143-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MkOfMemB.lean#L143-L155

import Mathlib
import Definitions.hex_3f.hex_84.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_FlatL
import Definitions.hex_f2.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHCompEqSmul
import Definitions.hex_9a.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MkOfMemB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Tw CrystallineSemistableComparison.Ls GlobalTheory.CompanionTheory.LsRho
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowFlat
variable {W : Type} [CommRing W]
variable {A B C : Cx.{1} W} {f : Cx.Hom A B (RingHom.id W)} {g : Cx.Hom B C (RingHom.id W)}

theorem GlobalTheory.CompanionTheory.TowFlat.cn_nat {A' B' C' : Cx.{1} W} {f' : Cx.Hom A' B' (RingHom.id W)} {g' : Cx.Hom B' C' (RingHom.id W)}
    (hS : Ses f g) (hS' : Ses f' g') (α : Cx.Hom A A' (RingHom.id W)) (μ : Cx.Hom B B' (RingHom.id W))
    (γ : Cx.Hom C C' (RingHom.id W)) (j : ℕ)
    (hf : ∀ x, f'.f (j + 1) (α.f (j + 1) x) = μ.f (j + 1) (f.f (j + 1) x))
    (hg : ∀ x, g'.f j (μ.f j x) = γ.f j (g.f j x)) (x : C.H j) :
    cn hS' j (γ.mapH j x) = α.mapH (j + 1) (cn hS j x) := by sorry
