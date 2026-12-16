-- Prove2me | Theorems.hex_00.hex_62.Thm_GlobalTheory_MixXTorusValue_siegelRule_of_conj
-- name    : GlobalTheory.MixXTorusValue.siegelRule_of_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:53:54.283677+00:00
-- url     : https://prove2.me/theorems/00624e2a-332b-545d-8421-564ea71af057
-- title:
--   Mix XTorus Value: siegel Rule of conj
-- statement:
--   The Mix XTorus Value construction uses the siegel Rule of conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneIntegral.lean#L18-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneIntegral.lean#L18-L65

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_86.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairRealStatement
import Definitions.hex_2a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairFiniteStatement
import Definitions.hex_cb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModulusOfNormEqAbsStatement
import Definitions.hex_8a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneIntegral
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.MixXTorusValue

theorem GlobalTheory.MixXTorusValue.siegelRule_of_conj {R E : Type} [CommRing R] [Invertible (2 : R)] [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
    {C : TestClass R} {ψ : AddChar R ℂ} {ξ : E} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {JA : Matrix α α E} {JB : Matrix β β E} {κ : Type} [Fintype κ] {d : Darboux (symp c ξ JA JB) κ}
    {χ : Eˣ →* Circle} {ν : Type} [Fintype ν] [DecidableEq ν] {Cy Cy' : Matrix β ν E}
    {om : UG c JB →* Module.End ℂ ((κ → R) → ℂ)} (hs : IsSplitting C ψ d (actB c) om)
    (hS : SiegelRule c C ψ ξ JA JB d χ Cy om) (g : UG c JB) (S : GL ν E)
    (hg : ((g : GL β E) : Matrix β β E) * Cy' = Cy * (S : Matrix ν ν E)) :
    SiegelRule c C ψ ξ JA JB d χ Cy' om := by sorry
