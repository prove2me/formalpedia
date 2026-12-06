-- Prove2me | solution 1 for GlobalTheory.LevelActionPinned.actLev_record
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:01:12.020026+00:00
-- url     : https://prove2.me/submissions/eb14f466-b630-4012-b909-eeeb2e0215c4

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_b2.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActLevOfLiftsOfEqOne
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_9c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecond
import Definitions.hex_5d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVecMemOfFrame
import Theorems.hex_c3.hex_03.Thm_GlobalTheory_LevelActionPinned_actLev_of_levIs
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LevelActionPinned
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
  Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
theorem solution {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T0 D.R.m}
    (C : Core D) [Algebra C.Q.c.F D.what₂.LL] (R : RealDat D A C.Q.c.F) (i : Fin D.R.m) {Tp : Type} {tup : Tp → T0}
    (O : OMDat C R i Tp tup) {μ₀ t : T0} {I : Ideal (𝓞 D.host.E)}
    {ι : (C.Q.Dw ((i : ℕ) + 1)).La →ₗ[𝓞 D.host.E] (Fin (Wc D i).rank → D.host.E)}
    (hQ : C.Q.Pins) (hR : R.toLevCh.Is μ₀) (hι : LatEmb (Wc D i) ι) (hh : HalfIs R t C.Q.l.Mb I)
    (hlev : LevIs R i ι C.Q.l.M (Mfr C.Q.l) O.lev) :
    ActLev (Xo := C.Q.Xo ((i : ℕ) + 1)) C.Q.c O.lev2 ∧ ActLev (Xo := C.Q.Xo ((i : ℕ) + 1)) O.c' O.lev2 := by
  have hpq : 1 ≤ (C.Q.Dw ((i : ℕ) + 1)).p + (C.Q.Dw ((i : ℕ) + 1)).q := by
    have h : (C.Q.Dw ((i : ℕ) + 1)).p = D.R.k + ((i : ℕ) + 1) - 1 := (hQ.2.2.2 _ ⟨Nat.le_add_left _ _, i.2⟩).1
    have := D.R.m_add_three_le_k
    omega
  exact ⟨actLev_of_levIs R i _ _ hpq hQ.2.1.2 hι (hR.βW i) hh.1 hlev,
    actLev_of_levIs R i _ _ hpq hQ.2.1.2 hι (hR.βW i) hh.1 hlev⟩
