-- Prove2me | Theorems.hex_1a.hex_32.Thm_Formalism_MainNotions_N_KHf_trL_apply
-- name    : Formalism.MainNotions.N.KHf.trL_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T18:38:41.169426+00:00
-- url     : https://prove2.me/theorems/1a32b60a-a67e-55b6-9c4f-0e8f85fd97a5
-- title:
--   KHf: tr L apply
-- statement:
--   The KHf construction uses the tr L apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesContinuousLattice.lean#L102-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/FiniteClassesContinuousLattice.lean#L102-L102

import Definitions.hex_90.hex_e4.Def_Formalism_AdmissibleDesigns_NonemptyPl
import Definitions.hex_ba.hex_f2.Def_Formalism_WeaklyAdmissibleFiltrations_CrystallineStableLifts_Galois
import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
set_option linter.style.haveILetI false
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KHf
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations
variable {O : Type} [CommRing O] [IsDomain O] {LL : Type} [Field LL] (e : FractionRing O ≃+* LL)
variable {V : Type} [AddCommGroup V] [Module (FractionRing O) V]
variable {Qp : Type} [Field Qp] [Algebra Qp LL]
variable [TopologicalSpace LL]
variable [Module O V] [IsScalarTower O (FractionRing O) V]
  {W : Type} [AddCommGroup W] [Module (FractionRing O) W] [Module O W] [IsScalarTower O (FractionRing O) W]

theorem Formalism.MainNotions.N.KHf.trL_apply (f : V →ₗ[O] W) (v : TrV e V) : trL e f v = (f v : W) := by sorry
