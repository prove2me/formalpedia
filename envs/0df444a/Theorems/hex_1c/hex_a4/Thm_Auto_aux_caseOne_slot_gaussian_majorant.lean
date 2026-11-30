-- Prove2me | Theorems.hex_1c.hex_a4.Thm_Auto_aux_caseOne_slot_gaussian_majorant
-- name    : Auto.aux_caseOne_slot_gaussian_majorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:32:51.68928+00:00
-- url     : https://prove2.me/theorems/1ca403cd-c7dc-5147-bc53-8fc64b000fd1
-- title:
--   Auto: aux case One slot gaussian majorant
-- statement:
--   The Auto construction uses the aux case One slot gaussian majorant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7637-L7761
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7637-L7761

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

theorem Auto.aux_caseOne_slot_gaussian_majorant
    (p : SequencePair) (hp : ∀ r : Fin 2, SpacedSequence (p r))
    (u : Fin 2) (j : ℤ) (v : RealPlane) :
    aux_caseOneSlotProduct j v (p, u) ≤
      8 * Real.exp (2 * Real.pi) *
        ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
          aux_dominatingGaussianTerm
            (fun r k => (2 : ℝ) ^ (m r) * p r k) u j v := by sorry
