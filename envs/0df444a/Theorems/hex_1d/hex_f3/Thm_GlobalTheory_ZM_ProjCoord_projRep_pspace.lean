-- Prove2me | Theorems.hex_1d.hex_f3.Thm_GlobalTheory_ZM_ProjCoord_projRep_pspace
-- name    : GlobalTheory.ZM.ProjCoord.projRep_pspace
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T05:45:53.712485+00:00
-- url     : https://prove2.me/theorems/1df3d9cc-a87d-5c17-b49e-17b0aa767806
-- title:
--   Proj Coord: proj Rep pspace
-- statement:
--   The Proj Coord construction uses the proj Rep pspace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ModuliSpaces/ExistsTwoPoints.lean#L92-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ModuliSpaces/ExistsTwoPoints.lean#L92-L101

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_e4.hex_05.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_ExistsTwoPoints
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MvPolynomial TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.ProjFrac
noncomputable section
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZM.ProjCoord
variable {R : Type} [CommRing R] {N : ℕ} {A : Type} [CommRing A] {Y : Scheme.{0}}

theorem GlobalTheory.ZM.ProjCoord.projRep_pspace (R : Type) [CommRing R] (N : ℕ) :
    ProjRep (⊥ : Ideal (MvPolynomial (Fin (N + 1)) R)) (PSpace.str R N) ((O1 R N).pull (𝟙 _))
      (fun a => Cartier.secPull (coord R N a) (𝟙 _)) := by sorry
