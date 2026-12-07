-- Prove2me | Theorems.hex_41.hex_d4.Thm_GlobalTheory_ArchDecay_HeisWeil_rho_add
-- name    : GlobalTheory.ArchDecay.HeisWeil.rho_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:37:24.370461+00:00
-- url     : https://prove2.me/theorems/41d4ab8a-d939-5893-96b3-c07ba5d82218
-- title:
--   Heis Weil: rho add
-- statement:
--   The Heis Weil construction uses the rho add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergDerivArchimedeanWeilRepIntertwine.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergDerivArchimedeanWeilRepIntertwine.lean#L21-L24

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WordAppend
import Definitions.hex_9d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppSmul
import Definitions.hex_fa.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchHeisenbergDerivativesExistStatement
import Definitions.hex_f1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchActionReadingsCompatible
import Definitions.hex_a0.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivArchimedeanWeilRepIntertwine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory.ArchDecay
noncomputable section
open GlobalTheory GlobalTheory.ArchDecay GlobalTheory.ArchDecay.HeisWeil
variable {R : Type} [CommRing R] [Invertible (2 : R)] {V : Type} [AddCommGroup V] [Module R V] {Bf : V → V → R}
  {κ : Type} [Fintype κ]

theorem GlobalTheory.ArchDecay.HeisWeil.rho_add (dc : Darboux Bf κ) (ψ : AddChar R ℂ) (w : V) (f g : (κ → R) → ℂ) :
    dc.rho ψ w (f + g) = dc.rho ψ w f + dc.rho ψ w g := by sorry
