-- Prove2me | Theorems.hex_3a.hex_9d.Thm_Auto_aux_dyadic_gaussian_term_integrable
-- name    : Auto.aux_dyadic_gaussian_term_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:05:07.862132+00:00
-- url     : https://prove2.me/theorems/3a9d6a56-d330-56b2-b67e-3b3b5557df71
-- title:
--   Auto: aux dyadic gaussian term integrable
-- statement:
--   The Auto construction uses the aux dyadic gaussian term integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5935-L5950
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L5935-L5950

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section

theorem Auto.aux_dyadic_gaussian_term_integrable
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (m : Fin 2 → ℕ) :
    Integrable (fun v : RealPlane =>
      aux_gaussianDominationWeight m *
        aux_dominatingGaussianTerm
          (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v) := by sorry
