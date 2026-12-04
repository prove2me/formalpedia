-- Prove2me | Theorems.hex_21.hex_fd.Thm_GlobalTheory_MomT_ChiMove_relDet_companion
-- name    : GlobalTheory.MomT.ChiMove.relDet_companion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:34:18.476502+00:00
-- url     : https://prove2.me/theorems/21fd747e-3819-5bac-941e-908b651e6b45
-- title:
--   Chi Move: rel Det companion
-- statement:
--   The Chi Move construction uses the rel Det companion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelDetCompanion.lean#L174-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/RelDetCompanion.lean#L174-L229

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_d4.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DetIdNormOneMul
import Definitions.hex_bd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimeUnder
import Definitions.hex_78.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelDetCompanion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.ChiMove
open GlobalTheory.CharValCompare GlobalTheory.RelDetIdeal GlobalTheory.IdealTransport
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}

theorem GlobalTheory.MomT.ChiMove.relDet_companion {SG : Finset (HeightOneSpectrum (𝓞 E))} {ϖ : 𝓞 E} (d : DecoSet E n (divs ϖ) SG)
    {N'' : Submodule (𝓞 E) (Sp E n)} (h0 : ϖ ≠ 0) (hcop : IsCoprime ϖ (cO E ϖ)) (hsq : ∀ P ∈ divs ϖ, ϖ ∉ P.asIdeal ^ 2)
    (hN'' : IsSdLat N'') (h1 : ∀ y ∈ d.1.N, (ϖ : E) • y ∈ N'') (h2 : ∀ y ∈ N'', star (ϖ : E) • y ∈ d.1.N)
    (h3 : ∀ (P : ↥(divs ϖ)) (y : Sp E n), y ∈ localization₂ P.1.asIdeal N'' ↔ y ∈ d.1.at P.1 ∧ d.1.f P y = 0) :
    relDet d.1.N N'' = Submodule.span (𝓞 E) {(ϖ : E) / star (ϖ : E)} := by sorry
