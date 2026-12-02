-- Prove2me | Theorems.hex_46.hex_64.Thm_CrystallineSemistableComparison_Onto_OmegaRestriction_isOm_res
-- name    : CrystallineSemistableComparison.Onto.OmegaRestriction.isOm_res
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T11:05:24.618208+00:00
-- url     : https://prove2.me/theorems/46640114-dac9-5e67-83a9-68fb9e27717f
-- title:
--   Omega Restriction: is Om res
-- statement:
--   The Omega Restriction construction uses the is Om res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/LiftsNonempty.lean#L94-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/LiftsNonempty.lean#L94-L104

import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_b8.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OntoFormLawsStatement
import Definitions.hex_fd.hex_89.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_LiftsNonempty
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.OmegaRestriction
variable {K : Type} [Field K] {Z : Scheme.{0}} (q : Z ⟶ Spec (CommRingCat.of K))

theorem CrystallineSemistableComparison.Onto.OmegaRestriction.isOm_res {V V' : Z.Opens} (h : V' ≤ V) (k : inU q V' ≤ inU q V) (hFL : FormLaws) (a : ℕ)
    (e : Om K (Sec q V) a →ₗ[K] HV q V a a) (e' : Om K (Sec q V') a →ₗ[K] HV q V' a a)
    (he : IsOm q V a e) (he' : IsOm q V' a e') (ω : Om K (Sec q V) a) :
    (resU (G q a) k).pull a (e ω) = e' (omMap (phi q h) a ω) := by sorry
