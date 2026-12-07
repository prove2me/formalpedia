-- Prove2me | Theorems.hex_47.hex_55.Thm_GlobalTheory_ArchHeis_refFin_add_liftV
-- name    : GlobalTheory.ArchHeis.refFin_add_liftV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:03:22.270488+00:00
-- url     : https://prove2.me/theorems/47557435-cf87-58bc-96ff-9b835ce42012
-- title:
--   Arch Heis: ref Fin add lift V
-- statement:
--   The Arch Heis construction uses the ref Fin add lift V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchimedeanWeilOperatorIntertwinesSchroedinger.lean#L56-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchimedeanWeilOperatorIntertwinesSchroedinger.lean#L56-L62

import Mathlib
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchActOne
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_cb.hex_c6.Def_GroundTheory_GlobalFields_Adele_Approximation
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanWeilOperatorIntertwinesSchroedinger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ArchUniq GlobalTheory.ArchUniq.Coord GlobalTheory.ArchLine
open scoped Matrix Classical SchwartzMap
noncomputable section
open GlobalTheory GlobalTheory.ArchHeis
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ArchHeis.refFin_add_liftV {κ : Type} (x : κ → AF F) (y : κ → mixedEmbedding.mixedSpace F) :
    refFin κ (x + liftV y) = refFin κ x := by sorry
