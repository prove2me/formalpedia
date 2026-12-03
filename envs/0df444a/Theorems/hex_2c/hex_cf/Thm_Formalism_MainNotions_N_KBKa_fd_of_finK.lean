-- Prove2me | Theorems.hex_2c.hex_cf.Thm_Formalism_MainNotions_N_KBKa_fd_of_finK
-- name    : Formalism.MainNotions.N.KBKa.fd_of_finK
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:41:19.113335+00:00
-- url     : https://prove2.me/theorems/2ccf7af8-5085-59c4-a494-51a58461d6aa
-- title:
--   KBKa: fd of fin K
-- statement:
--   The KBKa construction uses the fd of fin K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoboundaryMemFiniteClasses.lean#L119-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoboundaryMemFiniteClasses.lean#L119-L134

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_28.hex_84.Def_Formalism_AdmissibleDesigns_CoboundaryMemFiniteClasses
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
open Formalism.BasicNotions Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KBKa
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N.KHf ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  [TopologicalSpace (FractionRing O)] [IsTopologicalAddGroup (FractionRing O)]
  [ContinuousSMul O (FractionRing O)]
  {LL : Type} [Field LL] [TopologicalSpace LL] [IsTopologicalRing LL] (e : FractionRing O ≃+* LL)

theorem Formalism.MainNotions.N.KBKa.fd_of_finK {V : Type} [AddCommGroup V] [Module (FractionRing O) V]
    [hV : Module.Finite (FractionRing O) V] : FiniteDimensional LL (TrV e V) := by sorry
