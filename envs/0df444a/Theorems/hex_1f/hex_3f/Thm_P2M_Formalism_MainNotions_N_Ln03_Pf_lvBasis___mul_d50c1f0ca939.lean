-- Prove2me | Theorems.hex_1f.hex_3f.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis___mul_d50c1f0ca939
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis___mul_d50c1f0ca939
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:24:24.896078+00:00
-- url     : https://prove2.me/theorems/1f3f486d-f4b7-47c8-9c6f-02858e623354
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf lv Basis   mul d50c1f0ca939: P2 M Formalism Main Notions N Ln03 Pf lv Basis   mul d50c1f0ca939
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf lv Basis   mul d50c1f0ca939 construction uses the P2 M Formalism Main Notions N Ln03 Pf lv Basis   mul d50c1f0ca939 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvBasisPhi.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvBasisPhi.lean#L25-L31

import Definitions.hex_9c.hex_86.Def_Formalism_WeaklyAdmissibleFiltrations_Statement
import Definitions.hex_a2.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfLvBasisPhi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations TensorProduct
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL : Type} [Field LL] [Algebra Qp LL]
    {V : Type} [AddCommGroup V] [Module LL V] [Module Qp V] [IsScalarTower Qp LL V]

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis___mul_d50c1f0ca939 (c : K₀) (x : V ⊗[Qp] B) :
    mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) (PD.σ c) (φVB PD (LL := LL) (V := V) x) =
      φVB PD (LL := LL) (V := V) (mulVB (K₀ := K₀) (B := B) (V := V) (LL := LL) c x) := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«lvBasis_φ_mul» := P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis___mul_d50c1f0ca939
