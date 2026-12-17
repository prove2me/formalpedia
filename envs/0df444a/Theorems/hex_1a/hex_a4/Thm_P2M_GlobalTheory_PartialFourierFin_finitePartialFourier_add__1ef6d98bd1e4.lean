-- Prove2me | Theorems.hex_1a.hex_a4.Thm_P2M_GlobalTheory_PartialFourierFin_finitePartialFourier_add__1ef6d98bd1e4
-- name    : P2M_GlobalTheory_PartialFourierFin_finitePartialFourier_add__1ef6d98bd1e4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:23:09.788487+00:00
-- url     : https://prove2.me/theorems/1aa4249f-66c4-5cb5-b4c2-95d46a7cfe78
-- title:
--   P2 M Global Theory Partial Fourier Fin finite Partial Fourier add  1ef6d98bd1e4: P2 M Global Theory Partial Fourier Fin finite Partial Fourier add  1ef6d98bd1e4
-- statement:
--   The P2 M Global Theory Partial Fourier Fin finite Partial Fourier add  1ef6d98bd1e4 construction uses the P2 M Global Theory Partial Fourier Fin finite Partial Fourier add  1ef6d98bd1e4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinitePartialFourierBijective.lean#L204-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinitePartialFourierBijective.lean#L204-L206

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ec.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestriction
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRealisedOnAdelicSchwartzWeylFourier
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
import Definitions.hex_90.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePartialFourierBijective
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar GlobalTheory.DblEval
open GlobalTheory.Doubling (absE)
open scoped Classical
attribute [local instance] GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele
  GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
  GlobalTheory.DiagForm.measAf GlobalTheory.DiagForm.borelAf
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix
noncomputable section
open GlobalTheory GlobalTheory.PartialFourierFin
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem P2M_GlobalTheory_PartialFourierFin_finitePartialFourier_add__1ef6d98bd1e4 {f g : (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F) → ℂ} (hf : f ∈ finiteSchwartzBruhatPi F)
    (hg : g ∈ finiteSchwartzBruhatPi F) : B0 (f + g) = B0 f + B0 g := by sorry

alias «GlobalTheory».«PartialFourierFin».«finitePartialFourier_add'» := P2M_GlobalTheory_PartialFourierFin_finitePartialFourier_add__1ef6d98bd1e4
