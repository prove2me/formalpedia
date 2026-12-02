-- Prove2me | Theorems.hex_44.hex_43.Thm_Formalism_MainNotions_N_Ln03_K8_span_classes
-- name    : Formalism.MainNotions.N.Ln03.K8.span_classes
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T20:28:27.260337+00:00
-- url     : https://prove2.me/theorems/44435126-8a2f-50aa-b3d4-a71aef681610
-- title:
--   K8: span classes
-- statement:
--   The K8 construction uses the span classes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/GradedClassDecomposition.lean#L221-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/LevelKernelDetection/GradedClassDecomposition.lean#L221-L280

import Definitions.hex_2b.hex_84.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_LevBMemFil
import Definitions.hex_aa.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_KerEqOfSpan
import Definitions.hex_a3.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_GradedClassDecomposition
import Theorems.hex_e4.hex_3f.Thm_Formalism_MainNotions_N_Ln03_K8_levB_mem_fil

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.K8
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    {Lb : LevB W} {hR : Ring9 W} {uZ : ℤ_[PD.p]ˣ} {ιZ : ℤ_[PD.p] →+* O}
    {T : LocLat G Qp LL O} {C : Coord W (baseIdOf hR) T} {c : ZMod n}

theorem Formalism.MainNotions.N.Ln03.K8.span_classes (hP4 : LevelMapHodgeFiltration W) (hcrys : IsCrys PD T.ρ)
    (hLb : ∀ (i : ZMod n) (ζ : LL) (x : ↥(W.N T)) (k : ℤ),
      W.levN T i ζ x k = ιV PD (LL := LL) (V := T.V) (Lb.levB T i ζ x k))
    (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀) (s : ℕ) (hfilt : IsFilt (FilD W T c s)) (ζ : Rs LL PD.p s)
    {r : ℕ} (e : Fin r → C.V) (he : ∀ j, e j ∈ (latOf C).N c)
    (hspan : Submodule.span (PowerSeries O) (Set.range e) = (latOf C).N c) :
    Submodule.span LL (Set.range fun j => (Submodule.Quotient.mk
      ⟨fun k => (⟨Lb.levB T c ζ ⟨C.t c (e j), he j⟩ k, Lb.mem T c ζ ⟨C.t c (e j), he j⟩ k⟩ : Dc W T c),
        fun k _ => levB_mem_fil hP4 hcrys hLb s ζ _ k⟩ : GrQ (FilD W T c s))) = ⊤ := by sorry
