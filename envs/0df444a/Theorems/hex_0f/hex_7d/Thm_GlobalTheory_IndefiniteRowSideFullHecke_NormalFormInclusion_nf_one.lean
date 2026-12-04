-- Prove2me | Theorems.hex_0f.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_NormalFormInclusion_nf_one
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.NormalFormInclusion.nf_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:21:06.957467+00:00
-- url     : https://prove2.me/theorems/0f7d454b-ad6a-5c5c-b7e5-c4e9ca2e084a
-- title:
--   Normal Form Inclusion: nf one
-- statement:
--   The Normal Form Inclusion construction uses the nf one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/NormalFormInclusion.lean#L78-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/NormalFormInclusion.lean#L78-L145

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_08.hex_ac.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_NormalFormInclusion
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.NormalFormInclusion
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {R : Ranks}

theorem GlobalTheory.IndefiniteRowSideFullHecke.NormalFormInclusion.nf_one (Pr : Primes X) (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)) (hP : P ∉ Pr.vGs) : NF Pr j P (1 : AutY X R j) := by sorry
