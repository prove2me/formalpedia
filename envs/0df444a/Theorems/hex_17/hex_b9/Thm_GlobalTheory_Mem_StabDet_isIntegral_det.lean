-- Prove2me | Theorems.hex_17.hex_b9.Thm_GlobalTheory_Mem_StabDet_isIntegral_det
-- name    : GlobalTheory.Mem.StabDet.isIntegral_det
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:53:16.471567+00:00
-- url     : https://prove2.me/theorems/17b9e1ee-e4dd-4951-961a-8bcad5531904
-- title:
--   Stab Det: is Integral det
-- statement:
--   The Stab Det construction uses the is Integral det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryLatticeStabilizerDetRoot.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryLatticeStabilizerDetRoot.lean#L11-L14

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_f0.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsIntegralDetOfIsIntegral
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Theorems.hex_7c.hex_8e.Thm_UpperTheory_Reformulated_B_Ybf4_isIntegral_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.DIV
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.StabDet

theorem GlobalTheory.Mem.StabDet.isIntegral_det {E : Type} [Field E] [NumberField E] {N : ℕ} (L : Submodule (𝓞 E) (Fin N → E))
    (hfg : L.FG) (hsp : Submodule.span E (L : Set (Fin N → E)) = ⊤) (γ : Matrix (Fin N) (Fin N) E)
    (hγ : ∀ v ∈ L, γ.mulVec v ∈ L) : IsIntegral ℤ γ.det := by sorry
