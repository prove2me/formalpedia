-- Prove2me | Theorems.hex_05.hex_a0.Thm_P2M_Formalism_MainNotions_N_Ln03_Pf_pfMapFl___f7c7a51211b8
-- name    : P2M_Formalism_MainNotions_N_Ln03_Pf_pfMapFl___f7c7a51211b8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:13:33.952132+00:00
-- url     : https://prove2.me/theorems/05a04168-270d-4675-ac70-2e822ecab18a
-- title:
--   P2 M Formalism Main Notions N Ln03 Pf pf Map Fl   f7c7a51211b8: P2 M Formalism Main Notions N Ln03 Pf pf Map Fl   f7c7a51211b8
-- statement:
--   The P2 M Formalism Main Notions N Ln03 Pf pf Map Fl   f7c7a51211b8 construction uses the P2 M Formalism Main Notions N Ln03 Pf pf Map Fl   f7c7a51211b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapFl.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/PfMapFl.lean#L53-L56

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

theorem P2M_Formalism_MainNotions_N_Ln03_Pf_pfMapFl___f7c7a51211b8 (z : T₁.V ⊗[Qp] B) :
    φVB PD (LL := LL) (V := T₂.V) (pfMapFl_Fb F z) =
      pfMapFl_Fb F (φVB PD (LL := LL) (V := T₁.V) z) := by sorry

alias «Formalism».«MainNotions».«N».«Ln03».«Pf».«pfMapFl_φ» := P2M_Formalism_MainNotions_N_Ln03_Pf_pfMapFl___f7c7a51211b8
