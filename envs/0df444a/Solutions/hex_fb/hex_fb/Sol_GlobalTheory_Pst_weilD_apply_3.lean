-- Prove2me | solution 3 for GlobalTheory.Pst.weilD_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:09.355412+00:00
-- url     : https://prove2.me/submissions/670ca146-bb5e-4a02-b389-b65e4ab3a764

import Mathlib
import Definitions.hex_49.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqOfPowEqOneOfNormSubLt
import Definitions.hex_00.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFrobeniusSemisimplification
import Definitions.hex_10.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNilpotentZpowSubOne
import Definitions.hex_23.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanMkQOneTmul
import Definitions.hex_df.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteDimensionalLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Polynomial TensorProduct Module
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.Pst
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
  {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
variable (Bw : LocBridge l E Ω (Dec (F := E) A) O)
variable {Bw}
variable (Bw) (h : IsPlaceOver A w)
variable {Bw h} [IsAlgClosure E Ω]
variable (P : LocPrime l) {LL : Type} [Field LL] [Algebra ℚ_[l] LL]
  {V : Type} [AddCommGroup V] [Module LL V] [Module ℚ_[l] V] [IsScalarTower ℚ_[l] LL V]
variable (Bw h) (ρ : Representation LL ↥(GK Bw.Kw) V) [FiniteDimensional ↥(MaximalUnramifiedExtension l) (DpstUr P ρ)]
theorem solution (σ : ↥(Weil h)) : weilD Bw h P ρ σ = actD P ρ (weilToGK Bw h σ) *
    ((phiU P ρ ^ (-alpha l σ) : (End LL ↥(Dpst P ρ))ˣ) : End LL ↥(Dpst P ρ)) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold End; try unfold Dpst; first | rfl | simp_all | ring | omega | grind | aesop)
