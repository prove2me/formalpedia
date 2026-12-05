-- Prove2me | Theorems.hex_08.hex_9c.Thm_GlobalTheory_T_finiteAdelic_mem_frameStabilizer_of_latticeTransport
-- name    : GlobalTheory.T.finiteAdelic_mem_frameStabilizer_of_latticeTransport
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:31:48.881876+00:00
-- url     : https://prove2.me/theorems/089c2842-a54d-5b1b-84ac-ff3901288dd8
-- title:
--   T: finite Adelic mem frame Stabilizer of lattice Transport
-- statement:
--   The T construction uses the finite Adelic mem frame Stabilizer of lattice Transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteAdelicMemFrameStabilizerOfLatticeTransportStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FiniteAdelicMemFrameStabilizerOfLatticeTransportStatement.lean#L13-L14

import Mathlib
import Definitions.hex_3c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAdelicMemFrameStabilizerOfLatticeTransport
import Mathlib
import Definitions.hex_73.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThPDatumEq
import Definitions.hex_b7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAdelicMemFrameStabilizerOfLatticeTransportStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finiteAdelic_mem_frameStabilizer_of_latticeTransport : ∀ (D : D7) (V : HSp D) (L : Lt D.host.E V.rank) (β : GL (Fin V.rank) (Lev.EAf D)), Formalism.L2.DIV.IsFrame β L → ∀ k : GA D V, IsMov (fmt V k) L L → Lev.finE V k ∈ Formalism.L2.DIV.St β := by sorry
