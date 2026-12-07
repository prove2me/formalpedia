-- Prove2me | Theorems.hex_15.hex_01.Thm_P2M_PositivityTheory_ThKW_SerA_symplOHF_two__28e6ee67c5b3
-- name    : P2M_PositivityTheory_ThKW_SerA_symplOHF_two__28e6ee67c5b3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:03:18.689969+00:00
-- url     : https://prove2.me/theorems/1501280a-dfb9-5c47-a6b9-a1f70dd29f60
-- title:
--   P2 M Positivity Theory Th KW Ser A sympl OHF two  28e6ee67c5b3: P2 M Positivity Theory Th KW Ser A sympl OHF two  28e6ee67c5b3
-- statement:
--   The P2 M Positivity Theory Th KW Ser A sympl OHF two  28e6ee67c5b3 construction uses the P2 M Positivity Theory Th KW Ser A sympl OHF two  28e6ee67c5b3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutSerA.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/AutSerA.lean#L37-L38

import Definitions.hex_ae.hex_11.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutLat
import Definitions.hex_a4.hex_dc.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_HermitianFormRealCoordinateMatrixHermitianDetNeZ
import Definitions.hex_b5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianPoincareSeriesThetaVacuum
import Definitions.hex_0b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardTraceAddCharIsStandardCharOfAdmissibleCM
import Definitions.hex_eb.hex_d0.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_AutSerA
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix Topology Kronecker ComplexOrder Classical
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil GlobalTheory.FinLatF GlobalTheory.RealWeilF GlobalTheory.WeilPartsF
open PositivityTheory PositivityTheory.ThKW
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {θ : InfinitePlace F → (Ainf F ⊗[F] E →+* ℂ)} {ι : (InfinitePlace F → ℂ) →+ AEF F E}
  {Λ : Submodule (𝓞 E) (Matrix (Fin nT) (Fin nS) E)} {hc : HeisClosedF σ JS JT ξ₀ B.ψ} {w : 𝓞 E} {lam : ℕ →* ℂ}
  {Om : GAF σ JS × GAF σ JT →* Module.End ℂ (thetaSubF σ JS JT ξ₀ B.ψ)}
  {s : Matrix (IxF F nS nT) (IxF F nS nT) ℂ}
open scoped ContDiff
open PositivityTheory.ThKW.SerA

theorem P2M_PositivityTheory_ThKW_SerA_symplOHF_two__28e6ee67c5b3 (x y : WOF F E nS nT) : symplOHF σ JS JT ξ₀ x (2 • y) = symplOF σ JS JT ξ₀ x y := by sorry

alias «PositivityTheory».«ThKW».«SerA».«symplOHF_two'» := P2M_PositivityTheory_ThKW_SerA_symplOHF_two__28e6ee67c5b3
