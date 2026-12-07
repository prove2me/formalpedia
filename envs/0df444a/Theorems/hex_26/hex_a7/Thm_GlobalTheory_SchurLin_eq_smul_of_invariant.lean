-- Prove2me | Theorems.hex_26.hex_a7.Thm_GlobalTheory_SchurLin_eq_smul_of_invariant
-- name    : GlobalTheory.SchurLin.eq_smul_of_invariant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:30:29.520564+00:00
-- url     : https://prove2.me/theorems/26a7eb2a-e0db-5fcc-a327-232c64c5b244
-- title:
--   Schur Lin: eq smul of invariant
-- statement:
--   The Schur Lin construction uses the eq smul of invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveHomogeneousOperatorLinear.lean#L69-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveHomogeneousOperatorLinear.lean#L69-L125

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_3a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunctionStatement
import Definitions.hex_2c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousOperatorLinear
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Filter Topology
open GlobalTheory GlobalTheory.SchurLin
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
variable (A : (V → ℂ) → V → ℂ)

theorem GlobalTheory.SchurLin.eq_smul_of_invariant
    (hadd : ∀ f ∈ SB V, ∀ f' ∈ SB V, A (f + f') = A f + A f')
    (hsmul : ∀ (c : ℂ), ∀ f ∈ SB V, A (c • f) = c • A f)
    (htr : ∀ Z : V, ∀ f ∈ SB V, A (fun Y => f (Y + Z)) = fun Y => A f (Y + Z))
    (U : AddSubgroup V) (ho : IsOpen (U : Set V)) (hc : IsCompact (U : Set V)) (c : ℂ)
    (hA : A ((U : Set V).indicator 1) = c • (U : Set V).indicator 1)
    {f : V → ℂ} (hf : f ∈ SB V) (hinv : ∀ Y, ∀ u ∈ U, f (Y + u) = f Y) : A f = c • f := by sorry
