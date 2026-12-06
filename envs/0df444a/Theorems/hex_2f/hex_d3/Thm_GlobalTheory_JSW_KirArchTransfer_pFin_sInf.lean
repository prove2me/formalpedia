-- Prove2me | Theorems.hex_2f.hex_d3.Thm_GlobalTheory_JSW_KirArchTransfer_pFin_sInf
-- name    : GlobalTheory.JSW.KirArchTransfer.pFin_sInf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:44:54.815653+00:00
-- url     : https://prove2.me/theorems/2fd35800-a4b7-5fb7-a656-044927d05eb2
-- title:
--   Kir Arch Transfer: p Fin s Inf
-- statement:
--   The Kir Arch Transfer construction uses the p Fin s Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiLocalKirillovArchimedeanKernelComplexPlaces.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiLocalKirillovArchimedeanKernelComplexPlaces.lean#L32-L32

import Mathlib
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_f1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KirillovArchimedeanTotallyComplexMirabolicStatement
import Definitions.hex_40.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiLocalKirillovArchimedeanKernelComplexPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KirArchTransfer
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.KirArchTransfer.pFin_sInf (x : Cinf E) : pFin E (sInf E x) = 0 := by sorry
