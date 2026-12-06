-- Prove2me | Theorems.hex_36.hex_95.Thm_GlobalTheory_DetInv_PadicInclusionHoms_iSup_eig_eq_top_of_isSplitting
-- name    : GlobalTheory.DetInv.PadicInclusionHoms.iSup_eig_eq_top_of_isSplitting
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:21:36.946131+00:00
-- url     : https://prove2.me/theorems/3695bb54-9279-5f2a-907c-a6f356324a42
-- title:
--   Padic Inclusion Homs: i Sup eig eq top of is Splitting
-- statement:
--   The Padic Inclusion Homs construction uses the i Sup eig eq top of is Splitting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumTieNumberFieldPoint.lean#L72-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumTieNumberFieldPoint.lean#L72-L91

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_0a.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicRingHomEqCanonical
import Definitions.hex_17.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieRankEqFinrankEigenInter
import Definitions.hex_e5.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarAction
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichKernelRangeExact
import Definitions.hex_3a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieNumberFieldPoint
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.PadicInclusionHoms
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] {Λ : Type} [CommRing Λ]

theorem GlobalTheory.DetInv.PadicInclusionHoms.iSup_eig_eq_top_of_isSplitting {C : Type} [Field C] [Algebra O C] {h : ℕ}
    (ρ : ℤ_[p] ⊗[ℤ] Λ →+* Matrix (Fin h) (Fin h) O)
    (hρ : ∀ r, ρ (algebraMap ℤ_[p] _ r) = padicToO p O r • (1 : Matrix (Fin h) (Fin h) O))
    {J : Type} [Finite J] {τ : J → Λ →+* O} (hτ : EigenSplit.IsSplitting (embC C τ)) :
    (⨆ σ : ℤ_[p] ⊗[ℤ] Λ →+* O, eig C ρ σ) = ⊤ := by sorry
