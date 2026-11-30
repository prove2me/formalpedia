-- Prove2me | Theorems.hex_1f.hex_0d.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_pfMapFl__pow_8fa77c2e451e
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_pfMapFl__pow_8fa77c2e451e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:58:17.87295+00:00
-- url     : https://prove2.me/theorems/1f0dce8e-97bd-5503-b14c-e1eada138300
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf pf Map Fl  pow 8fa77c2e451e: P2 M Formalism Main Notions N Ln03 Pf pf Map Fl  pow 8fa77c2e451e
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf pf Map Fl  pow 8fa77c2e451e construction uses the P2 M Formalism Main Notions N Ln03 Pf pf Map Fl  pow 8fa77c2e451e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapFl.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapFl.lean#L58-L64

import Definitions.hex_a6.hex_50.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinalLevelsOf
import Definitions.hex_05.hex_53.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_PfMapFl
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03 TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
variable {T₁ T₂ : LocLat G Qp LL O} (F : LatHom T₁.L T₂.L)

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_pfMapFl__pow_8fa77c2e451e (s : ℕ) (z : T₁.V ⊗[Qp] B) :
    ((φVB PD (LL := LL) (V := T₂.V) : Module.End LL (T₂.V ⊗[Qp] B)) ^ s)
        (pfMapFl_Fb F z) =
      pfMapFl_Fb F (((φVB PD (LL := LL) (V := T₁.V) : Module.End LL (T₁.V ⊗[Qp] B)) ^ s) z) := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«pfMapFl_φpow» := P2M_Formalism_MainNotions_N_Ln03_Pf_pfMapFl__pow_8fa77c2e451e
