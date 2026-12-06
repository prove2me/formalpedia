-- Prove2me | solution 1 for GlobalTheory.T.restricted_lattice_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:06:16.6595+00:00
-- url     : https://prove2.me/submissions/a484975a-41c7-4e04-9f33-8f9141803255

import Mathlib
import Definitions.hex_cb.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSplit
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
import Definitions.hex_f7.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedLatticeSplitStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_01.hex_66.Thm_GlobalTheory_EisRestrictSplit_restrictedLattice_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E),
    IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y →
    ∀ (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)), GlobalTheory.EisLine.IsAdapted σ J X Y L a →
    ∀ z ∈ L0 σ J X Y L, ∀ i, ((Formalism.UG.cT (σ : E →+* E) (Y0 σ J X Y) * J0 σ J X Y) *ᵥ z) i • (X0 σ J X Y)ᵀ i ∈ L0 σ J X Y L ∧
      ((Formalism.UG.cT (σ : E →+* E) (X0 σ J X Y) * J0 σ J X Y) *ᵥ z) i • (Y0 σ J X Y)ᵀ i ∈ L0 σ J X Y L := by
  first | exact @GlobalTheory.EisRestrictSplit.restrictedLattice_split | exact GlobalTheory.EisRestrictSplit.restrictedLattice_split | (intros; apply GlobalTheory.EisRestrictSplit.restrictedLattice_split <;> assumption)
end _root_.GlobalTheory.T
