-- Prove2me | Theorems.hex_27.hex_51.Thm_GlobalTheory_TopStep_tameFr_thDistC
-- name    : GlobalTheory.TopStep.tameFr_thDistC
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:40:12.753159+00:00
-- url     : https://prove2.me/theorems/27514ece-4a9d-5d7e-9277-0be1f21f2ca9
-- title:
--   Top Step: tame Fr th Dist C
-- statement:
--   The Top Step construction uses the tame Fr th Dist C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/RedPDivOfUnit.lean#L150-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/RedPDivOfUnit.lean#L150-L163

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_df.hex_2d.Def_Formalism_LocalToGlobal_Columns_RowFormsLemmas
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPEqZeroOfDiv
import Definitions.hex_3d.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_RedPDivOfUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.TopStep
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))

theorem GlobalTheory.TopStep.tameFr_thDistC (A : Amb X) {a b : ℕ} (Sall SB : Finset (HeightOneSpectrum (𝓞 X.E))) (D : ℕ)
    (mU : HeightOneSpectrum (𝓞 X.E) → X.Kˣ) (cq : SB → X.K) (ξ : ∀ P : SB, (𝓞 X.E ⧸ P.1.asIdeal)ˣ →* X.Kˣ)
    (lam : X.Tau → DomWeight a) (lam' : X.Tau → DomWeight b) (n : X.Tau → ℕ) :
    TameFr (thDistC A Sall SB D sel mU (fun P => LocE.locChar (qOf P.1) (cq P) (ξ P)) lam lam' n) := by sorry
