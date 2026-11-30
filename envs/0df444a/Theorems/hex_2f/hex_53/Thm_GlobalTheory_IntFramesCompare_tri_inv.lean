-- Prove2me | Theorems.hex_2f.hex_53.Thm_GlobalTheory_IntFramesCompare_tri_inv
-- name    : GlobalTheory.IntFramesCompare.tri_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:42:56.527204+00:00
-- url     : https://prove2.me/theorems/2f53e1a0-8717-5819-8710-b76031476dc0
-- title:
--   Int Frames Compare: tri inv
-- statement:
--   The Int Frames Compare construction uses the tri inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsTanAtOfGenericFibre.lean#L43-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/IsTanAtOfGenericFibre.lean#L43-L57

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_17.hex_20.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPf
import Definitions.hex_31.hex_a6.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_EigenLatticeFrames
import Definitions.hex_9b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUnique
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_e0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTanAtOfGenericFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IntFramesCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.EigenLatticeFrames GlobalTheory.Reg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
variable {S : Type} [Field S] {x : Sp S ⟶ Xo.X} {m : ℕ} {u v : Fin m → (Sp (DualNumber S) ⟶ Xo.univ.t.G.left)}

theorem GlobalTheory.IntFramesCompare.tri_inv (hu : ∀ i, IsTanAt x (u i)) (hv : ∀ i, IsTanAt x (v i))
    (h : ∀ i, ∃ cf : Fin m → S, cf i ≠ 0 ∧ (∀ j, i < j → cf j = 0) ∧ IsCombAt x v cf (u i)) :
    ∃ N : Matrix (Fin m) (Fin m) S, IsUnit N.det ∧
      ∀ i, N i i ≠ 0 ∧ (∀ j, i < j → N i j = 0) ∧ IsCombAt x u (N i) (v i) := by sorry
