-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeInd.finrank_DdR_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T06:21:16.583063+00:00
-- url     : https://prove2.me/submissions/fce13de1-c324-4427-b395-b09f6d7c5981

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
import Theorems.hex_ba.hex_62.Thm_GlobalTheory_Pst_BridgeInd_finrank_eq_of_mem_iff
import Theorems.hex_91.hex_5a.Thm_GlobalTheory_Pst_BridgeInd_mem_DdR_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Pst Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.Pst
open GlobalTheory.Pst.BridgeInd
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
  {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
variable {K K' : FinExt l} {g : GQ l} {ρ : Representation LL ↥(GK K) V} {ρ' : Representation LL ↥(GK K') V}
  (hρ : ∀ (h : ↥(GK K)) (h' : ↥(GK K')), (h' : GQ l) = g * h * g⁻¹ → ρ' h' = ρ h)
variable (hK : ∀ x, x ∈ K.1 ↔ g x ∈ K'.1)
include hρ hK
namespace GlobalTheory.Pst.BridgeInd
theorem _root_.solution : finrank LL ↥(DdR (P.PD K) ρ) = finrank LL ↥(DdR (P.PD K') ρ') :=
  finrank_eq_of_mem_iff _ _ _ (mem_DdR_conj P hρ hK)
end GlobalTheory.Pst.BridgeInd
