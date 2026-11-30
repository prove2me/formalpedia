-- Prove2me | Theorems.hex_3e.hex_3c.Thm_Formalism_L2_SG_Pf_CondStd_condAllTR_of
-- name    : Formalism.L2.SG.Pf.CondStd.condAllTR_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:33:10.227173+00:00
-- url     : https://prove2.me/theorems/3e3cbc61-06f0-562d-94a9-a0a64dfe1111
-- title:
--   Cond Std: cond All TR of
-- statement:
--   The Cond Std construction uses the cond All TR of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/CondStd.lean#L125-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/HaarTransversals/UnitaryHaarProducts/CondStd.lean#L125-L234

import Mathlib
import Definitions.hex_20.hex_07.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_StdChar
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_a1.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictRing
import Definitions.hex_2b.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Topology Filter
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CondStd
open Formalism.L2.SG.Pf.StdChar

theorem Formalism.L2.SG.Pf.CondStd.condAllTR_of (hL : LocTrDual) (F : Type) [Field F] [NumberField F] [IsTotallyReal F]
    (ψ : AddChar (AF F) ℂ) (h1 : IsCharAF F ψ) (h2 : Formalism.L2.SG.LocVol.IsStdChar ψ)
    (v : HeightOneSpectrum (𝓞 F)) (x : Fv F v) :
    (∀ y ∈ v.adicCompletionIntegers F, psiV F ψ v (x * y) = 1) ↔
      Formalism.L2.SG.LocVol.dV v * x ∈ v.adicCompletionIntegers F := by sorry
