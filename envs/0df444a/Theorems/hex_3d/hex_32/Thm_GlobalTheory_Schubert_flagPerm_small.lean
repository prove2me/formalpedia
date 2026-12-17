-- Prove2me | Theorems.hex_3d.hex_32.Thm_GlobalTheory_Schubert_flagPerm_small
-- name    : GlobalTheory.Schubert.flagPerm_small
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:42:22.296223+00:00
-- url     : https://prove2.me/theorems/3d32a7a3-6439-5b50-a73d-447861fe8a08
-- title:
--   Schubert: flag Perm small
-- statement:
--   The Schubert construction uses the flag Perm small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DegFlFlagMapRenamePerm.lean#L86-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DegFlFlagMapRenamePerm.lean#L86-L105

import Definitions.hex_a2.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchubGamApply
import Definitions.hex_bc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DegFlFlagMapRenamePerm
import Theorems.hex_4b.hex_3c.Thm_GlobalTheory_AllWt_conj_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Classical
noncomputable section
open GlobalTheory GlobalTheory.Schubert
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.Schubert.flagPerm_small {H : Host E} (Dw : Datum H) (w : ∀ τ, Equiv.Perm (Fin (Dw.mult τ))) {σ : E →+* ℂ}
    (hσ : ¬ σ (H.rt : E) = H.rt0) (i : Fin (Dw.mult σ)) (hi : Dw.p + (Dw.q - 1 - (i : ℕ)) < Dw.p + Dw.q) :
    ((flagPerm Dw w ⟨conjEmb σ, GlobalTheory.AllWt.conj_mem hσ⟩ ⟨Dw.p + (Dw.q - 1 - (i : ℕ)), hi⟩ : Fin (Dw.p + Dw.q)) : ℕ) =
      Dw.p + (Dw.q - 1 - ((w σ i : Fin (Dw.mult σ)) : ℕ)) := by sorry
