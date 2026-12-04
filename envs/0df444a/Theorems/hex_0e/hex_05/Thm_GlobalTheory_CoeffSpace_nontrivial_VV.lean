-- Prove2me | Theorems.hex_0e.hex_05.Thm_GlobalTheory_CoeffSpace_nontrivial_VV
-- name    : GlobalTheory.CoeffSpace.nontrivial_VV
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:48:37.937774+00:00
-- url     : https://prove2.me/theorems/0e05874f-a154-555c-af05-5eaf7706ee2f
-- title:
--   Coeff Space: nontrivial VV
-- statement:
--   The Coeff Space construction uses the nontrivial VV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NontrivialWeylCoefficientSpace.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NontrivialWeylCoefficientSpace.lean#L10-L22

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_b9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialWeylCoefficientSpace
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CoeffSpace

theorem GlobalTheory.CoeffSpace.nontrivial_VV : ∀ (K : Type) [Field K] (ι : Type) [Fintype ι] (n : ℕ) (lam : ι → DomWeight n), Nontrivial (Formalism.L2.DIV.VV K lam) := by sorry
