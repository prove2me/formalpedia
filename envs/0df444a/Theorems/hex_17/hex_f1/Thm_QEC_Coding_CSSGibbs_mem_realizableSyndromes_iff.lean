-- Prove2me | Theorems.hex_17.hex_f1.Thm_QEC_Coding_CSSGibbs_mem_realizableSyndromes_iff
-- name    : QEC.Coding.CSSGibbs.mem_realizableSyndromes_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T09:06:27.477413+00:00
-- url     : https://prove2.me/theorems/17f1198c-5046-488c-aed8-d110c12cd2e6
-- title:
--   CSSGibbs: mem realizable Syndromes iff
-- statement:
--   The CSSGibbs construction uses the mem realizable Syndromes iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Spectrum.lean#L88-L99
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/CSS/GibbsSyndrome/Spectrum.lean#L88-L99

import Definitions.hex_58.hex_82.Def_QEC_Coding_CSS_GibbsSyndrome_Projectors
import Definitions.hex_c7.hex_b3.Def_QEC_Coding_CSS_GibbsSyndrome_Spectrum
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.CSSGibbs
open Classical PauliSymplectic StabilizerCode Semantics
open scoped BigOperators
variable {ι κP κQ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κP] [Fintype κQ] [DecidableEq κP] [DecidableEq κQ]
variable (P : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κP)
  (Q : Word (ZMod 2) ι →ₗ[ZMod 2] Word (ZMod 2) κQ)
  (horth : ∀ p q, wordPairing (parityCheckRow P p) (parityCheckRow Q q) = 0)
attribute [local instance] QEC.Coding.CSSGibbs._p2m_local_instance_ea4515a18e_14
attribute [local instance] QEC.Coding.CSSGibbs._p2m_local_instance_ea4515a18e_15

theorem QEC.Coding.CSSGibbs.mem_realizableSyndromes_iff (s : Word (ZMod 2) (Sum κP κQ)) :
    s ∈ realizableSyndromes P Q ↔
      (fun p => s (.inl p)) ∈ LinearMap.range P ∧
      (fun q => s (.inr q)) ∈ LinearMap.range Q := by sorry
