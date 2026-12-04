-- Prove2me | Theorems.hex_38.hex_4e.Thm_P2M_GlobalTheory_ColPeriod_csOf_apply__a0ff0b31d2a8
-- name    : P2M_GlobalTheory_ColPeriod_csOf_apply__a0ff0b31d2a8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:56:35.313295+00:00
-- url     : https://prove2.me/theorems/384ef6d2-894d-5599-a359-5fced8eff164
-- title:
--   P2 M Global Theory Col Period cs Of apply  a0ff0b31d2a8: P2 M Global Theory Col Period cs Of apply  a0ff0b31d2a8
-- statement:
--   The P2 M Global Theory Col Period cs Of apply  a0ff0b31d2a8 construction uses the P2 M Global Theory Col Period cs Of apply  a0ff0b31d2a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotDvdCardOfInjective.lean#L263-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotDvdCardOfInjective.lean#L263-L266

import Mathlib
import Definitions.hex_7e.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BadPrimesPeriodBound
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedWeylLatticeHermitianDuality
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPDelStdOfIsBasisAt
import Definitions.hex_20.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotDvdCardOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV Polynomial
open scoped Matrix
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)

theorem P2M_GlobalTheory_ColPeriod_csOf_apply__a0ff0b31d2a8 {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K} (h : S.Ok) (s : S.Sec) {M M' : Type}
    [AddCommGroup M] [Module K M] [AddCommGroup M'] [Module K M'] (B : S.D → (M →ₗ[K] M' →ₗ[K] K)) (x : M) (y : M') :
    S.csOf h s B x y = letI := h.fintypeCl; ∑ c : S.Cl, (((S.toCSDOf h s).wt c : K))⁻¹ * B (s.rep c) x y := by sorry

alias «GlobalTheory».«ColPeriod».«csOf_apply₂» := P2M_GlobalTheory_ColPeriod_csOf_apply__a0ff0b31d2a8
