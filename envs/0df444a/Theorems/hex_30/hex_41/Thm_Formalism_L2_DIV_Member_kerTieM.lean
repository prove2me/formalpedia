-- Prove2me | Theorems.hex_30.hex_41.Thm_Formalism_L2_DIV_Member_kerTieM
-- name    : Formalism.L2.DIV.Member.kerTieM
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T10:09:51.916343+00:00
-- url     : https://prove2.me/theorems/30412930-02d5-5501-a595-98fc57de104a
-- title:
--   Member: ker Tie M
-- statement:
--   The Member construction uses the ker Tie M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/MemberDIV.lean#L180-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/MemberDIV.lean#L180-L188

import Mathlib
import Definitions.hex_ad.hex_f4.Def_Formalism_LocalToGlobal_Divisibility_ColPins
import Definitions.hex_a1.hex_ff.Def_Formalism_LocalToGlobal_Divisibility_HeckeCSDICommTrRep
import Definitions.hex_76.hex_e0.Def_Formalism_LocalToGlobal_Divisibility_MemberDIV
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Member
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Rows Formalism.L2.Col Formalism.L2.DIV
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : MainNotions.G.Inst D L} {Gl : MainNotions.G.LatInst D} {Kc : MainNotions.G.Consts} {Y : DivX D}
  {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX}
variable {X : Fields} {e : X.Tau → (X.E →+* D.what₂.LL)} {Pr : Primes (fieldsLL D X e)}
  {W : Wts (fieldsLL D X e) Pr.Word D.R} {Ch : Chars (fieldsLL D X e) Pr D.R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {Sg : Set ℕ} {Gc : ChGlob (fieldsLL D X e) D.R.m} {m2 : ℕ}
  (F : ColFam W Ch sel Sg Gc m2 D.what₂.Word) (hX : (fieldsLL D X e).Ok)
  (v0 : InfinitePlace D.what₂.LL) (TU : Finset (Tup X.F X.E D.what₂.LL Sg))
  (Xg : Finset (Formalism.L2.Col.G0 X.E Pr.vGs D.R.r → D.what₂.LL))
  (xiVal : Tup X.F X.E D.what₂.LL Sg → HeightOneSpectrum (𝓞 X.E) → D.what₂.LLˣ)
  (trIv : Fin D.R.m → (Formalism.L2.Col.LevOffI ∅ Pr.vGs ∅ × List ℕ → D.what₂.LL) →
    Formalism.L2.Col.LevOffI ∅ Pr.vGs ∅ × List ℕ → D.what₂.LL)
  (hE : ∀ x, (evGSD W Ch sel ((famM W Ch sel hX v0 TU Xg xiVal trIv).fam3.base3.μ0 : TupF (X := fieldsLL D X e) TU).1
      (rPsymF (R := D.R) Ch) (F.wd x)).Ok)
  (ev : ∀ (Zs : DefSub (famM W Ch sel hX v0 TU Xg xiVal trIv).fam3.amb3) (t : TupF (X := fieldsLL D X e) TU),
      (Fin (((famM W Ch sel hX v0 TU Xg xiVal trIv).side3 (rPsymF (R := D.R) Ch).grp (rPsymF (R := D.R) Ch).chr Zs).nV t) →
        D.what₂.LL) →ₗ[D.what₂.LL] V0X W Ch sel t.1 Xg (rPsymF (R := D.R) Ch))
  (Sp : ∀ Zs, SPer ((colM F hX v0 TU Xg xiVal trIv hE ev).face Zs))
variable {F hX v0 TU Xg xiVal trIv hE ev Sp} (T : TiedDataSK ex) (R : RestM F hX v0 TU Xg xiVal trIv hE ev Sp ex)

theorem Formalism.L2.DIV.Member.kerTieM (hXk : T.ker.X = fieldsLL D X e) (hPr : HEq Pr T.ker.Pr) (hCh : HEq Ch T.ker.Ch) (hsl : HEq sel T.ker.sel)
    (hSg : HEq Sg T.ker.S)
    (hmu : HEq (fun t : TupF (X := fieldsLL D X e) TU => t.1) (fun t : TupF (X := fieldsLL D X e) TU => T.ker.tup (R.I.tup t)))
    (hcst : HEq (fun t : TupF (X := fieldsLL D X e) TU => F.cst t.1) (fun t : TupF (X := fieldsLL D X e) TU => T.ker.cst (R.I.tup t)))
    (hLi : HEq (fun t : TupF (X := fieldsLL D X e) TU => F.Li t.1) (fun t : TupF (X := fieldsLL D X e) TU => T.ker.idx (R.I.tup t)))
    (hm2 : m2 = T.ker.m2) (hGc : HEq Gc T.ker.glob)
    (hAm : HEq F.Am (Formalism.L2.Ker.ambOf T.ker.seam T.ker.B T.ker.χ T.ker.cD)) (hwd : HEq F.wd T.ker.word) :
    ColTieT T R.extendedDatum X e (colM F hX v0 TU Xg xiVal trIv hE ev) := by sorry
