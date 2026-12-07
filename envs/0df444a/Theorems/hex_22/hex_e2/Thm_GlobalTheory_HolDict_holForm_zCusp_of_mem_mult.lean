-- Prove2me | Theorems.hex_22.hex_e2.Thm_GlobalTheory_HolDict_holForm_zCusp_of_mem_mult
-- name    : GlobalTheory.HolDict.holForm_zCusp_of_mem_mult
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:16:47.887589+00:00
-- url     : https://prove2.me/theorems/22e2a9a7-1dd7-5eb7-bd23-02f76520ca3f
-- title:
--   Hol Dict: hol Form z Cusp of mem mult
-- statement:
--   The Hol Dict construction uses the hol Form z Cusp of mem mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicCuspFormOfExtremalVectorMultiplicity.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicCuspFormOfExtremalVectorMultiplicity.lean#L14-L20

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_1d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicityMapExtremalVectorHolomorphicTypeStatement
import Definitions.hex_46.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransvectionCuspidalOfRapidDecayHolomorphicTypeStatement
import Definitions.hex_e3.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicCuspFormOfExtremalVectorMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict

theorem GlobalTheory.HolDict.holForm_zCusp_of_mem_mult : GlobalTheory.Published.CuspRapidDecay → ∀ (D : D7) (θ : InfFam D) (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S) (w : D.what₂.Tau → Fin V.rank → ℤ) (v : M.Vec), IsInfFam θ → HolShape M → WtIs M w → IsExtVec M v → ∀ (J : Set (GA D V)) (χ : GA D V → ℂ), ∀ T ∈ Mult θ M J χ, HolForm θ M w J χ (T v) ∧ ZCusp V (T v) := by sorry
