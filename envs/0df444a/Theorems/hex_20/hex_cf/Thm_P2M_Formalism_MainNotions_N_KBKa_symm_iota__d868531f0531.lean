-- Prove2me | Theorems.hex_20.hex_cf.Thm_P2M_Formalism_MainNotions_N_KBKa_symm_iota__d868531f0531
-- name    : P2M_Formalism_MainNotions_N_KBKa_symm_iota__d868531f0531
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:41:15.505043+00:00
-- url     : https://prove2.me/theorems/20cf1eed-ea8f-547c-b0f4-d839c4491293
-- title:
--   P2 M Formalism Main Notions N KBKa symm iota  d868531f0531: P2 M Formalism Main Notions N KBKa symm iota  d868531f0531
-- statement:
--   The P2 M Formalism Main Notions N KBKa symm iota  d868531f0531 construction uses the P2 M Formalism Main Notions N KBKa symm iota  d868531f0531 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoboundaryMemFiniteClasses.lean#L353-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/AdmissibleDesigns/CoboundaryMemFiniteClasses.lean#L353-L354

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
  {Γ : Type} [Group Γ] [TopologicalSpace Γ]
  {LL : Type} [Field LL] [TopologicalSpace LL] [IsTopologicalRing LL] (e : FractionRing O ≃+* LL)
  {G : Type} [Group G] [TopologicalSpace G] (ι : G →* Γ)
  {V : Type} [AddCommGroup V] [Module O V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul O V] [Module (FractionRing O) V] [IsScalarTower O (FractionRing O) V]

theorem P2M_Formalism_MainNotions_N_KBKa_symm_iota__d868531f0531 (h : G ≃ₜ Γ) (hh : ∀ g, h g = ι g) (g : G) : h.symm (ι g) = g := by sorry

alias «Formalism».«MainNotions».«N».«KBKa».«symm_iota'» := P2M_Formalism_MainNotions_N_KBKa_symm_iota__d868531f0531
