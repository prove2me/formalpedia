-- Prove2me | Theorems.hex_11.hex_f6.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis___Dcris_ea3c5c97d0be
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis___Dcris_ea3c5c97d0be
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:23:57.012574+00:00
-- url     : https://prove2.me/theorems/11f62d7f-ccee-4cb0-a3f3-192ad7dc729c
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf lv Basis   Dcris ea3c5c97d0be: P2 M Formalism Main Notions N Ln03 Pf lv Basis   Dcris ea3c5c97d0be
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf lv Basis   Dcris ea3c5c97d0be construction uses the P2 M Formalism Main Notions N Ln03 Pf lv Basis   Dcris ea3c5c97d0be property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvBasisPhi.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfLvBasisPhi.lean#L42-L46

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

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis___Dcris_ea3c5c97d0be (ρ : Representation LL G V) {x : V ⊗[Qp] B} (hx : x ∈ Dcris PD ρ) :
    φVB PD (LL := LL) (V := V) x ∈ Dcris PD ρ := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«lvBasis_φ_Dcris» := P2M_Formalism_MainNotions_N_Ln03_Pf_lvBasis___Dcris_ea3c5c97d0be
