-- Prove2me | Theorems.hex_21.hex_5f.Thm_Formalism_MainNotions_N_KBKa_mk_smul
-- name    : Formalism.MainNotions.N.KBKa.mk_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:41:03.58012+00:00
-- url     : https://prove2.me/theorems/215fcb9a-e2af-529a-a0d1-19c84918f69c
-- title:
--   KBKa: mk smul
-- statement:
--   The KBKa construction uses the mk smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoboundaryMemFiniteClasses.lean#L160-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoboundaryMemFiniteClasses.lean#L160-L180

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
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {V : Type} [AddCommGroup V] [Module O V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V]

theorem Formalism.MainNotions.N.KBKa.mk_smul (ρ : Representation O Γ V) [ContinuousConstSMul (FractionRing O) V]
    [Module (FractionRing O) (H1 ρ)] [IsScalarTower O (FractionRing O) (H1 ρ)]
    (k : FractionRing O) (c : Z1 ρ) :
    ∃ kc : Z1 ρ, (kc : Γ → V) = k • (c : Γ → V) ∧
      Submodule.mkQ ((B1 ρ).comap (Z1 ρ).subtype) kc = k • Submodule.mkQ _ c := by sorry
