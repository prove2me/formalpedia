-- Prove2me | solution 1 for GlobalTheory.FinLatHeis.phaseF_rhoFF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:38.974333+00:00
-- url     : https://prove2.me/submissions/449379c2-2f34-44f2-9ae3-09f0fbde8a6c

import Mathlib
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfFinite
import Definitions.hex_74.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormUnitaryPairAction
import Definitions.hex_7d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerRepNormalizesHeisenbergFinite
import Theorems.hex_a0.hex_58.Thm_GlobalTheory_FinLatHeis_symplOHF_actOF
import Theorems.hex_c6.hex_ca.Thm_GlobalTheory_FinLatF_coe_rhoFF


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
noncomputable section
open GlobalTheory GlobalTheory.FinLatHeis
open GlobalTheory.FinLatF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
  {ξ₀ : E} {ψ : AddChar (AF F) ℂ}
namespace GlobalTheory.FinLatHeis
theorem _root_.solution (hS : IsHermND σ JS) (w : 𝓞 E) (p : GAF σ JS × GAF σ JT) (x : XFF F E nS nT) :
    phaseF σ JS JT ξ₀ ψ w (rhoFF σ JS JT p x) = phaseF σ JS JT ξ₀ ψ w x := by
  rw [phaseF, phaseF, coe_rhoFF, ← actOF_smul, symplOHF_actOF hS]
end GlobalTheory.FinLatHeis
