-- Prove2me | Theorems.hex_08.hex_86.Thm_Formalism_FourierDecayAlt_P_FormNormSumIdentities_char_conj
-- name    : Formalism.FourierDecayAlt.P.FormNormSumIdentities.char_conj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:06:07.147647+00:00
-- url     : https://prove2.me/theorems/08866922-191e-597a-8971-cdb10cc5b08a
-- title:
--   Form Norm Sum Identities: char conj
-- statement:
--   The Form Norm Sum Identities construction uses the char conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L94-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PbGermRateLowBOfParts.lean#L94-L100

import Definitions.hex_1f.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizePtG
import Definitions.hex_4d.hex_7b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PtSizeToStd
import Definitions.hex_6f.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormSumLeOfForm
import Definitions.hex_49.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermRateSplit
import Definitions.hex_e6.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbGermRateLowBOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FormNormSumIdentities
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate InnerProductSpace
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.FormNormSumIdentities.char_conj (S : C.HidaSetting E Wp Wq) (hg : (0 : ℝ) < (S.g : ℝ)) (b s : ℕ) (hs : 2 ≤ s) (x z : ℂ)
    (hx : x ≠ 0) :
    conj (G.psi (GermRealisation.betaL S) ((s : ℂ) * z * x)) =
      G.psi U.betaU ((s : ℂ) * GermFibreKernels.fs S.G.r (S.g : ℝ) b s z / GermFibreKernels.fs S.G.r (S.g : ℝ) b (s - 1) x⁻¹) := by sorry
