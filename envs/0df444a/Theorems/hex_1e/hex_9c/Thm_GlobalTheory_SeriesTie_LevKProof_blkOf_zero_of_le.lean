-- Prove2me | Theorems.hex_1e.hex_9c.Thm_GlobalTheory_SeriesTie_LevKProof_blkOf_zero_of_le
-- name    : GlobalTheory.SeriesTie.LevKProof.blkOf_zero_of_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:19:55.785569+00:00
-- url     : https://prove2.me/theorems/1e9cb8ec-a03b-522e-aa16-5caae2d8c8ce
-- title:
--   Lev KProof: blk Of zero of le
-- statement:
--   The Lev KProof construction uses the blk Of zero of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexPrincipalLevelEqRealisationPrincipalLevel.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComplexPrincipalLevelEqRealisationPrincipalLevel.lean#L15-L19

import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_05.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_HeckePin
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_66.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexPrincipalLevelEqRealisationPrincipalLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Lev Formalism.L2.DIV Formalism.IndefR.Mult
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie GlobalTheory.SeriesTie.LevKProof
variable {D : D7}

theorem GlobalTheory.SeriesTie.LevKProof.blkOf_zero_of_le {n r t : ℕ} (h : n ≤ r) : (blkOf r t : Fin n → ℕ) = fun _ => 0 := by sorry
