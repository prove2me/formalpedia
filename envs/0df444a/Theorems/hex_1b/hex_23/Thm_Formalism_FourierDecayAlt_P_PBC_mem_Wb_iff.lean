-- Prove2me | Theorems.hex_1b.hex_23.Thm_Formalism_FourierDecayAlt_P_PBC_mem_Wb_iff
-- name    : Formalism.FourierDecayAlt.P.PBC.mem_Wb_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:57:13.535563+00:00
-- url     : https://prove2.me/theorems/1b235641-71cd-58ed-b34b-309f5eaee3f0
-- title:
--   PBC: mem Wb iff
-- statement:
--   The PBC construction uses the mem Wb iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ImageProdLoc.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ImageProdLoc.lean#L17-L18

import Definitions.hex_31.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableInvCube
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
import Definitions.hex_17.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ImageProdLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.PBC.mem_Wb_iff (S : C.HidaSetting E Wp Wq) (m : ℕ) (u : S.W) : u ∈ S.base.Wb m ↔ u ∈ S.base.Wall ∧ S.base.cnt u ≤ m := by sorry
