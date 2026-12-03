-- Prove2me | Theorems.hex_0a.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fibreEquivComplex_value_eq_41ceb6ef1f9c
-- name    : P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fibreEquivComplex_value_eq_41ceb6ef1f9c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T02:33:53.713899+00:00
-- url     : https://prove2.me/theorems/0ac9cfce-c01b-5702-a811-f8f753ce6718
-- title:
--   P2 M Ground Theory Heights  Heights Sections Lattice FS fibre Equiv Complex value eq 41ceb6ef1f9c: P2 M Ground Theory Heights  Heights Sections Lattice FS fibre Equiv Complex value eq 41ceb6ef1f9c
-- statement:
--   The P2 M Ground Theory Heights  Heights Sections Lattice FS fibre Equiv Complex value eq 41ceb6ef1f9c construction uses the P2 M Ground Theory Heights  Heights Sections Lattice FS fibre Equiv Complex value eq 41ceb6ef1f9c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PFSNormConj.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HomogeneousLocalization/PFSNormConj.lean#L17-L23

import Mathlib
import Definitions.hex_dc.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_Statements
import Definitions.hex_65.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HomogeneousLocalization_PFSNormConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
open GroundTheory.Heights₂.Heights.SectionsLatticeFS
open ProjScheme

theorem P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fibreEquivComplex_value_eq_41ceb6ef1f9c {X : Scheme.{u}} {L : X.Modules} {p : X}
    (φ : locRing X p →+* ℂ) {U V : X.Opens} (hpU : p ∈ U) (hpV : p ∈ V)
    {e : ((preMod X).obj L).obj (op V)} (he : IsBasisOn ((preMod X).obj L) V e)
    (s : ((preMod X).obj L).obj (op U)) (r : locRing X p) (hr : germM hpU s = r • germM hpV e) :
    fibreEquivComplex φ hpV he (value φ hpU s) = φ r := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionsLatticeFS».«fibreEquivComplex_value_eq» := P2M_GroundTheory_Heights__Heights_SectionsLatticeFS_fibreEquivComplex_value_eq_41ceb6ef1f9c
