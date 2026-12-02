-- Prove2me | solution 1 for Hlawka310.triple_collision_bundle_5_1_83_85_41_64
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:44:54.439205+00:00
-- url     : https://prove2.me/submissions/44b04a30-6c6f-406e-bd8a-f03f4440c879

import Theorems.hex_49.hex_60.Thm_Hlawka310_clippedReplaySoundness


private theorem HlawkaSchatten.MiddlePrimal.ClippedChartTree.sound : ∀ {n ns nc nb : Nat} {M : HlawkaSchatten.MiddlePrimal.ClippedChartReplay n ns nc nb} {p : Real} {a b q : Rat}
  {grid : HlawkaSchatten.Threshold.PowerGrid n} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3},
  @HlawkaSchatten.MiddlePrimal.ClippedReplayFacts n ns nc nb M p a b q grid X →
    ∀ {R : HlawkaSchatten.MiddlePrimal.RatioRanges},
      R.Contains X
          (@HlawkaSchatten.MiddlePrimal.ChartReplay.orders n ns
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
            (@HlawkaSchatten.MiddlePrimal.ClippedChartReplay.core n ns nc nb M))
          (@HlawkaSchatten.MiddlePrimal.ChartReplay.signs n ns
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
            (@HlawkaSchatten.MiddlePrimal.ClippedChartReplay.core n ns nc nb M)) →
        ∀ (tree : HlawkaSchatten.MiddlePrimal.ClippedChartTree ns nc nb),
          @Eq.{1} Bool (@HlawkaSchatten.MiddlePrimal.ClippedChartTree.check n ns nc nb M R tree) Bool.true → False :=
  Hlawka310ClippedReplay.Facts.clippedTreeSound Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.RatioRanges.start_contains : ∀ {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {p : Real} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s →
    (HlawkaSchatten.MiddlePrimal.tailRatioRanges
          (@OfNat.ofNat.{0} Rat (nat_lit 1) (@Rat.instOfNat (nat_lit 1)))).Contains
      X o s :=
  Hlawka310ClippedReplay.Facts.startContains Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.chartFacts_of_triangle_powers : ∀ {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {a p : Real} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) a →
    @LE.le.{0} Real Real.instLE a p →
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
          (@Rat.cast.{0} Real Real.instRatCast θ.k) →
        @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
            (@Rat.cast.{0} Real Real.instRatCast θ.d) →
          @LT.lt.{0} Real Real.instLT (@Rat.cast.{0} Real Real.instRatCast θ.A)
              (@OfNat.ofNat.{0} Real (nat_lit 3)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) →
            @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                  (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                  (@Rat.cast.{0} Real Real.instRatCast θ.firstTail)) →
              @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                  (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                      (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                    (@Rat.cast.{0} Real Real.instRatCast θ.secondTail)) →
                @LE.le.{0} Real Real.instLE
                    (@OfNat.ofNat.{0} Real (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                        (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                          (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
                    (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                        (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                      a) →
                  @LE.le.{0} Real Real.instLE
                      (@OfNat.ofNat.{0} Real (nat_lit 3)
                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                          (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
                      (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                            (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                            (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                          (@Rat.cast.{0} Real Real.instRatCast θ.secondTail))
                        a) →
                    HlawkaSchatten.DiagonalCutoff4.OrderedChart p (@Rat.cast.{0} Real Real.instRatCast θ.k)
                        (@Rat.cast.{0} Real Real.instRatCast θ.A) (@Rat.cast.{0} Real Real.instRatCast θ.d) X o s →
                      HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s :=
  Hlawka310ClippedReplay.Facts.chartTrianglePowers Hlawka310.clippedReplaySoundness

@[simp] private theorem HlawkaSchatten.MiddlePrimal.dot_zero : ∀ (z : Fin (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))) → Real),
  @Eq.{1} Real
    (HlawkaSchatten.MiddlePrimal.dotForm
      (@OfNat.ofNat.{0} HlawkaSchatten.MiddlePrimal.FrameForm (nat_lit 0)
        (@Zero.toOfNat0.{0} HlawkaSchatten.MiddlePrimal.FrameForm
          (@Pi.instZero.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))) (fun a => Rat)
            fun i => @MulZeroClass.toZero.{0} Rat (@instMulZeroClassOfSemiring.{0} Rat Rat.semiring))))
      z)
    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) :=
  Hlawka310ClippedReplay.Facts.dotZero Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.ordered_chart_small_row_bank : ∀ {p K : Real} {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s →
    @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
        (@Rat.cast.{0} Real Real.instRatCast θ.k) →
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
          (@Rat.cast.{0} Real Real.instRatCast θ.d) →
        @LE.le.{0} Real Real.instLE (@Rat.cast.{0} Real Real.instRatCast θ.A)
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
              (@OfNat.ofNat.{0} Real (nat_lit 3)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                (@OfNat.ofNat.{0} Real (nat_lit 401523)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 401523) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat
                      (@OfNat.ofNat.{0} Nat (nat_lit 401522) (instOfNatNat (nat_lit 401522)))
                      (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 401521) (instOfNatNat (nat_lit 401521)))))))
                (@OfNat.ofNat.{0} Real (nat_lit 500000)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 500000) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat
                      (@OfNat.ofNat.{0} Nat (nat_lit 499999) (instOfNatNat (nat_lit 499999)))
                      (@Nat.instNeZeroSucc
                        (@OfNat.ofNat.{0} Nat (nat_lit 499998) (instOfNatNat (nat_lit 499998))))))))) →
          @LT.lt.{0} Real Real.instLT (HlawkaSchatten.DiagonalConstruction.tripleDeficit p K X)
              (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) →
            HlawkaSchatten.MiddlePrimal.SmallRowCutAt p K →
              And
                (∀ (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))),
                  @LT.lt.{0} Real Real.instLT
                    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                    (HlawkaSchatten.DiagonalCutoff4.signedPair X s i
                      (o i
                        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                          (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                            (nat_lit 0))))))
                (∀ (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))),
                  @LE.le.{0} Real Real.instLE
                    (@HlawkaSchatten.LinearCertificate.Row.eval
                      (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))
                      (HlawkaSchatten.MiddlePrimal.smallRow310Rule i) (HlawkaSchatten.MiddlePrimal.chartPoint p X))
                    (@Rat.cast.{0} Real Real.instRatCast
                      (@HlawkaSchatten.LinearCertificate.Row.bound
                        (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))
                        (HlawkaSchatten.MiddlePrimal.smallRow310Rule i)))) :=
  Hlawka310ClippedReplay.Facts.orderedSmallRows Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.Threshold.rational_rpow_lower : ∀ {x y p : Rat} (a b : HlawkaSchatten.Threshold.LogWitness),
  a.Valid x →
    b.Valid y →
      @LE.le.{0} Rat Rat.instLE (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0))) p →
        @LE.le.{0} Rat Rat.instLE (@Int.cast.{0} Rat Rat.instIntCast (@Prod.snd.{0, 0} Int Int b.bounds))
            (@HMul.hMul.{0, 0, 0} Rat Rat Rat (@instHMul.{0} Rat Rat.instMul) p
              (@Int.cast.{0} Rat Rat.instIntCast (@Prod.fst.{0, 0} Int Int a.bounds))) →
          @LE.le.{0} Real Real.instLE (@Rat.cast.{0} Real Real.instRatCast y)
            (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
              (@Rat.cast.{0} Real Real.instRatCast x) (@Rat.cast.{0} Real Real.instRatCast p)) :=
  Hlawka310ClippedReplay.Facts.rationalPowerLower Hlawka310.clippedReplaySoundness




namespace HlawkaSchatten.MiddlePrimal

private theorem asRow_eval (c : FrameForm) (d : ℚ) (z : Fin 16 → ℝ) :
    (asRow c d).eval z=dotForm c z := rfl

private theorem asRow_bound (c : FrameForm) (d : ℚ) : (asRow c d).bound=d := rfl

end HlawkaSchatten.MiddlePrimal



open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP16D5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228077524619, 10228077524622), (10457755635690, 10457755635693), (10689021058540, 10689021058543),
  (10921860825779, 10921860825782), (11156262265751, 11156262265754), (11392212991589, 11392212991592), (11629700890822, 11629700890825),
  (11868714115506, 11868714115509), (12109241072839, 12109241072842), (12351270416238, 12351270416241), (12594791036839, 12594791036842),
  (12839792055409, 12839792055412), (13086262814623, 13086262814626), (13334192871714, 13334192871717), (13583571991441, 13583571991444),
  (13834390139391, 13834390139394), (14086637475563, 14086637475566), (14340304348246, 14340304348249), (14595381288154, 14595381288157),
  (14851859002814, 14851859002817), (15109728371198, 15109728371201), (15368980438570, 15368980438573), (15629606411553, 15629606411556),
  (15891597653394, 15891597653397), (16154945679421, 16154945679424), (16419642152683, 16419642152686), (16685678879760, 16685678879763),
  (16953047806741, 16953047806744), (17221741015346, 17221741015349), (17491750719216, 17491750719219), (17763069260320, 17763069260323),
  (18035689105518, 18035689105521), (18309602843233, 18309602843236), (18584803180260, 18584803180263), (18861282938680, 18861282938683),
  (19139035052890, 19139035052893), (19418052566736, 19418052566739), (19698328630751, 19698328630754), (19979856499485, 19979856499488),
  (20262629528926, 20262629528929), (20546641174017, 20546641174020), (20831884986248, 20831884986251), (21118354611330, 21118354611333),
  (21406043786957, 21406043786960), (21694946340623, 21694946340626), (21985056187530, 21985056187533), (22276367328547, 22276367328550),
  (22568873848244, 22568873848247), (22862569912987, 22862569912990), (23157449769089, 23157449769092), (23453507741022, 23453507741025),
  (23750738229687, 23750738229690), (24049135710727, 24049135710730), (24348694732903, 24348694732906), (24649409916512, 24649409916515),
  (24951275951852, 24951275951855), (25254287597738, 25254287597741), (25558439680053, 25558439680056), (25863727090351, 25863727090354),
  (26170144784491, 26170144784494), (26477687781319, 26477687781322), (26786351161377, 26786351161380), (27096130065660, 27096130065663),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP16D5N64[i.val]!⟩

private theorem supportGridValid310SharedP16D5N64 : supportGrid310SharedP16D5N64.Valid (16/11:ℚ) (16/11:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal


open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

private theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _


private theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]


@[simp] private theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]


private theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)


private theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i


end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalCutoff6

private theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]

private theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel

private theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel

private theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel



end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

private theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)


private theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure


private theorem raw_pair_positive {p k A : ℝ} (hp : 1 ≤ p) (hk : 1 < k) (hA : A < 3)
    (X : Matrix3) (h : RawFrame p k A X) (i : Fin 3) : 0 < lpNorm p (pair X i) := by
  let N (j : Fin 3) := lpNorm p (X j)
  let P (j : Fin 3) := lpNorm p (pair X j)
  let T := lpNorm p (total X)
  have hd : RawLinearData k A X N P T := raw_linear_data hp X h
  change 0 < P i
  by_contra! hz
  have hi : P i = 0 := le_antisymm hz (hd.Pnonneg i)
  have ht : T = N i := by linarith only [hd.Tpair i,hd.Ntotal i,hi]
  have hn : N i < 3 := lt_of_le_of_lt ((hd.Ntotal i).trans hd.Tcap) hA
  have htotal : P 0 + P 1 + P 2 ≤ 3+N i := by
    fin_cases i
    · change P 0 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 0
      linarith only [hd.sum,hi,hd.Ptriangle 1,hd.Ptriangle 2]
    · change P 1 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 1
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 2]
    · change P 2 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 2
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 1]
  have hcross := mul_le_mul_of_nonneg_left htotal (show 0 ≤ k by linarith only [hk])
  have hpos := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)
  nlinarith only [hd.failure,ht,hcross,hpos]


end HlawkaSchatten.DiagonalCutoff4




open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.Checked5

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[709989513903386369385079018235103114238327483770062250120680124997900645537619171727096401895809919550433209928180126360252669834535211405677691784673416087307273464723640887792432593460533022377980182211345233270784172850505048607403174072194279415352079582379651825620837802859485615085182439917615858712185299104358902819222009327766405987076873968520183580549431346264683670069954657246829629789399354723179542,
  799401516094873526303604459349855256677886628983841797771442198909626740645515486827663830256884705240207905585555476805384405359919561689050973292165468853082592895610944907702187865027965058849339494882574319493722227012375495264030017990194630576297753702366792420331523774858927171777955537222805711521963512981291024063579583497689861684623131559777127611495146528076489075112245008694361855045330403770799520,
  1061916328054836783725968944458173624407562246930296865200863464331153157336879930072095866800330050455724085005619295333887565180627484818119402550655394147943889147628069825421890058018944813287494772159069937329179495534096202634376804524008442942316596018821849579212835877087010014651768930357715340348802754811889988076343356473886582394950755620969824637255985329020745467130927068698641566185879745024912676,
  768704691926425149379077208245201735259058543959041998153797985876208100121142763950377739953155702093420379547918186195967276164019268690114549801754749243159930182409274951988965778612021836681991848817526115130755013100846822191767863449504097434099147308638327781914499531552507411126481287966265257653430300126697874526202791702420067611485129651306516456889896788148897422465467844813307930585277115578067900,
  711547817852285258197433467106817458304092968410102655196963288617573117410500527465401213731295587826362834855602288572763300238612202426668733989756033782481507186937077867861952040813361537106169367535184528717307777524592135618515559168982950128186833692387409407265651271128381287089464748251943093339120464369567352050426513932181115781955364677311758256621174250058999413543911400437245671529830533014550066,
  101729192600181787208780799128249970706274855181591152251623849158167466355183071944664235057537519862318763478173673950751871749887141447133850529198488523]

private def model : ClippedChartReplay 64 86 20 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8245222852483/10000000000000:ℚ),(266277021479/625000000000:ℚ),(27373540843/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3061055532001/5000000000000:ℚ),(79649450891/156250000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4332095290029/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(255470279057/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(723209234931/1000000000000:ℚ),(79649450891/156250000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 86 20 4 :=
  .split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 12 149812875820876091238774271292262431269397860347609803039241074872334803137735992594098176938881027223296155869220710513665058270993258203786461041671728138050869076260474023881638144 (-107634696942918050223/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2810036336073348964866998521594591666655360818052384973208076559902845343993754404889047878724943055795507146857169278536569465078053063330281713586681227505365092456724772009021479561809086801292939317414311214499216393493837505833963768801579137 (-934238508010781308041/250000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2659629502940476022213576323528657351381103502051908050454765338766197994049591389298406899950285529565510794842834101066458249150614998777941927885927403018623877739486273123367883526738479687925546068273945512736441362234849233942688543045320962 (-75076258876633357971/20000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 11 558381381668873044221873007162343073389595345288909891557020185006680978977615289103581639366313637964188108520847354576280534124548223327657115974255875529453984448772 (-2341953591611943009/625000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2657223756264501733728286696126650836459588612842502971002316795608224108921471199470258387927088040500316018281724280535948512397694052002633226544215719156698886225664450083060167247146813784277925516761396570316046951360998674062941731507437697 (-231044425301892389823/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1941222290342718001977952423194752267954034899827024986564685556615443662996513394792159425506568727107088891704576004293075126179972341904024812393481223466478233753578732074318100978993283054491338802365506423778159010618764532451889196778709121 (-459095481112941775983/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1557387911300980856407701524149746337258074595379605747749153958963029301035480968089221888794350284441217900508146435510710636912002112219042668876539579074859994268710396959963837970467002084059176372216548006078216839892363188789214313944699145 (-234876532002465256359/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1292736632449147231187498153140415293959672499793782904724456379864241187045131415651432270324307843213897547445429256970184439810270340143889090580240392369293264002622320765861448516099593071036697809442461854322787795490516672033236112599584897 (-234648976852740858693/62500000000000000000:ℚ) true))))))
  (.split 0 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 3001698278690173277533398364506458725332558324122295452024473253815069683028832953081764198974054471681461949847644169157952789664152568389278019025783562667229573990588546838865505595398112656217557300414691344654738112437174011085071136166703235 (-930344218457293539/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1895479815520886927670649375897332367678231359574907372806025983065888222133938001026022575776682815680077569743964114440909890198633903428125255391095226252295675053378784132312428360592871679284974784689444805003153571798395731746540579635847299 (-917753924071141888563/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1466497118208993787908485377904251107657101715710975530419670020909165803346883590071065435464988864698439840776842687317187423501522839042726524368965926595087398677463600918620103436559500479796681141154780107926478124583406094578616150399037571 (-939354815073527724063/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1312501981668633875114953995300839696564477511952865886739224397842005044558295930607476273029648766791851226016859501785364007728410522241840578828141698808352705967280745596298278653133292154296020373719699570380203608659368791034328729182437643 (-117367954872431109741/31250000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 592390153693744756067878964288635223525752163482910753707892405120756014563906704823941423288036132360051783310550334423374585586630343952050019383069751661221878511644966252930084053023396799940893296438961369883022834764597171238921895738769671 (-466558993093735719477/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 819027603202359721329425672084233110352373951507195493556211142670780641588546594905357750262180344452874270841697997040261513539896578222887247685701923184170242543357379307422653604643421142220940731795994238691967490197449503262616018877915265 (-1827913559967711584271/500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 610939527968762616781032034874764214042364030405955214840779258180006569761940691740689261408890172064965638754002407006595919303574824791127877383255068698758583068049605327737097095957681210725305168844210738113584173982358018019779238128664705 (-376521970383535104657/100000000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 982644476193912815191799349733212208532065093450982114517827005250264494034016322443424801778080745778477178187821088822647142753033479668236362804136170157107341917798835341536825740472441377256580241981301429275529003470287695815271766349336707 (-23280889637498898351/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1109779235688887184919058555770377272836193040534375605159032870277462724212681774406656667653865526027422327048850908991267203820470065445185269097211833899060676204261793574254010186870073944317274528927581792121012924031760932174538258040193296 (-938769815536785627519/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 181268488401330413809583892524920639908267180884155471765440105849458181640946967353102897101980881920143398182165906718721612970743763893441224280310443737919281486943568412607751680811956465698336865036278433451173680784694406354126502184587393 (-235110465009224180253/62500000000000000000:ℚ) true))))))
  (.split 2 false
  (.leaf (decodeClippedLeaf 13 57295995930686451793023475583260685390229357087456134226630873602457917859404974045499260229732487423265178140663277318240782525524748675565851991937069809287055429104038690890640320703808741669281921 (-1860801689500523588241/500000000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1478158251246326886420853428304932872188179573529987690599473607865982261957356552508384812928198971269703797269585980498209623796221782418803906727836673160370914992275238397603127946617263878506614473530047504950888944337643738699856860527747340 (-117541037946718953129/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 13 31032105483013428619746784601458456373797106453512289345408899168827171935508496227283034804805562562728717100061371703107710030371937065892400798771680246779933817903129563915323677281660897704521857 (-232800759691683706779/62500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1102838119180504240673751031171971316284538123604853109968038161286545293904826345595215979631549901954836716461125582448793835200484300390076082595774268381258401233157375913078986873282969797966293003588971056526555602354847851427414613554004239 (-938192741890764253269/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 936594882004199402710996312606471945025373258511201035350110992478041882019784348663883600888961981525862329791781381709861090105800352089923717225387353814567126886073002944777672710923794178671113781476439702041206287751933113286678964852678929 (-467750015513578366527/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 32909153150958409459136720455212882070052602629879978746929398195795311278971780541662223484599343433305046687996734436453152551779010430402600991732423970910763642337148189201557139427367172131410049 (-186292101821426651889/50000000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤86) (j : Fin n) :
    Fin 86 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough86 : ∀ j : Fin 22,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h86 : j.val<86
  · let offset : Fin 22 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough86 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 86 20 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 12 149812875820876091238774271292262431269397860347609803039241074872334803137735992594098176938881027223296155869220710513665058270993258203786461041671728138050869076260474023881638144 (-107634696942918050223/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2810036336073348964866998521594591666655360818052384973208076559902845343993754404889047878724943055795507146857169278536569465078053063330281713586681227505365092456724772009021479561809086801292939317414311214499216393493837505833963768801579137 (-934238508010781308041/250000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 86 20 4 :=
  .leaf (decodeClippedLeaf 16 2659629502940476022213576323528657351381103502051908050454765338766197994049591389298406899950285529565510794842834101066458249150614998777941927885927403018623877739486273123367883526738479687925546068273945512736441362234849233942688543045320962 (-75076258876633357971/20000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 86 20 4 :=
  .leaf (decodeClippedLeaf 11 558381381668873044221873007162343073389595345288909891557020185006680978977615289103581639366313637964188108520847354576280534124548223327657115974255875529453984448772 (-2341953591611943009/625000000000000000:ℚ) true)

private theorem packedTree2OK : packedTree2.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 86 20 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2657223756264501733728286696126650836459588612842502971002316795608224108921471199470258387927088040500316018281724280535948512397694052002633226544215719156698886225664450083060167247146813784277925516761396570316046951360998674062941731507437697 (-231044425301892389823/62500000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1941222290342718001977952423194752267954034899827024986564685556615443662996513394792159425506568727107088891704576004293075126179972341904024812393481223466478233753578732074318100978993283054491338802365506423778159010618764532451889196778709121 (-459095481112941775983/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1557387911300980856407701524149746337258074595379605747749153958963029301035480968089221888794350284441217900508146435510710636912002112219042668876539579074859994268710396959963837970467002084059176372216548006078216839892363188789214313944699145 (-234876532002465256359/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1292736632449147231187498153140415293959672499793782904724456379864241187045131415651432270324307843213897547445429256970184439810270340143889090580240392369293264002622320765861448516099593071036697809442461854322787795490516672033236112599584897 (-234648976852740858693/62500000000000000000:ℚ) true))))

private theorem packedTree3OK : packedTree3.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 86 20 4 :=
  .split 0 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 86 20 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 3001698278690173277533398364506458725332558324122295452024473253815069683028832953081764198974054471681461949847644169157952789664152568389278019025783562667229573990588546838865505595398112656217557300414691344654738112437174011085071136166703235 (-930344218457293539/250000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1895479815520886927670649375897332367678231359574907372806025983065888222133938001026022575776682815680077569743964114440909890198633903428125255391095226252295675053378784132312428360592871679284974784689444805003153571798395731746540579635847299 (-917753924071141888563/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1466497118208993787908485377904251107657101715710975530419670020909165803346883590071065435464988864698439840776842687317187423501522839042726524368965926595087398677463600918620103436559500479796681141154780107926478124583406094578616150399037571 (-939354815073527724063/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1312501981668633875114953995300839696564477511952865886739224397842005044558295930607476273029648766791851226016859501785364007728410522241840578828141698808352705967280745596298278653133292154296020373719699570380203608659368791034328729182437643 (-117367954872431109741/31250000000000000000:ℚ) true))))

private theorem packedTree5OK : packedTree5.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 86 20 4 :=
  .leaf (decodeClippedLeaf 16 592390153693744756067878964288635223525752163482910753707892405120756014563906704823941423288036132360051783310550334423374585586630343952050019383069751661221878511644966252930084053023396799940893296438961369883022834764597171238921895738769671 (-466558993093735719477/125000000000000000000:ℚ) true)

private theorem packedTree6OK : packedTree6.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 86 20 4 :=
  .leaf (decodeClippedLeaf 16 819027603202359721329425672084233110352373951507195493556211142670780641588546594905357750262180344452874270841697997040261513539896578222887247685701923184170242543357379307422653604643421142220940731795994238691967490197449503262616018877915265 (-1827913559967711584271/500000000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 86 20 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 610939527968762616781032034874764214042364030405955214840779258180006569761940691740689261408890172064965638754002407006595919303574824791127877383255068698758583068049605327737097095957681210725305168844210738113584173982358018019779238128664705 (-376521970383535104657/100000000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 982644476193912815191799349733212208532065093450982114517827005250264494034016322443424801778080745778477178187821088822647142753033479668236362804136170157107341917798835341536825740472441377256580241981301429275529003470287695815271766349336707 (-23280889637498898351/6250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1109779235688887184919058555770377272836193040534375605159032870277462724212681774406656667653865526027422327048850908991267203820470065445185269097211833899060676204261793574254010186870073944317274528927581792121012924031760932174538258040193296 (-938769815536785627519/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 181268488401330413809583892524920639908267180884155471765440105849458181640946967353102897101980881920143398182165906718721612970743763893441224280310443737919281486943568412607751680811956465698336865036278433451173680784694406354126502184587393 (-235110465009224180253/62500000000000000000:ℚ) true)))

private theorem packedTree8OK : packedTree8.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 86 20 4 :=
  .split 2 false packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 86 20 4 :=
  .split 0 false packedTree6 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 86 20 4 :=
  .leaf (decodeClippedLeaf 13 57295995930686451793023475583260685390229357087456134226630873602457917859404974045499260229732487423265178140663277318240782525524748675565851991937069809287055429104038690890640320703808741669281921 (-1860801689500523588241/500000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 86 20 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1478158251246326886420853428304932872188179573529987690599473607865982261957356552508384812928198971269703797269585980498209623796221782418803906727836673160370914992275238397603127946617263878506614473530047504950888944337643738699856860527747340 (-117541037946718953129/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 13 31032105483013428619746784601458456373797106453512289345408899168827171935508496227283034804805562562728717100061371703107710030371937065892400798771680246779933817903129563915323677281660897704521857 (-232800759691683706779/62500000000000000000:ℚ) true))

private theorem packedTree12OK : packedTree12.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 86 20 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1102838119180504240673751031171971316284538123604853109968038161286545293904826345595215979631549901954836716461125582448793835200484300390076082595774268381258401233157375913078986873282969797966293003588971056526555602354847851427414613554004239 (-938192741890764253269/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 936594882004199402710996312606471945025373258511201035350110992478041882019784348663883600888961981525862329791781381709861090105800352089923717225387353814567126886073002944777672710923794178671113781476439702041206287751933113286678964852678929 (-467750015513578366527/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 13 32909153150958409459136720455212882070052602629879978746929398195795311278971780541662223484599343433305046687996734436453152551779010430402600991732423970910763642337148189201557139427367172131410049 (-186292101821426651889/50000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 true true).bisect 2 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 86 20 4 :=
  .split 2 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 true true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 86 20 4 :=
  .split 2 false packedTree11 packedTree14

private theorem packedTree15OK : packedTree15.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 86 20 4 :=
  .split 1 true packedTree10 packedTree15

private theorem packedTree16OK : packedTree16.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 86 20 4 :=
  .split 0 true packedTree5 packedTree16

private theorem packedTree17OK : packedTree17.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 86 20 4 :=
  .split 1 true packedTree4 packedTree17

private theorem packedTree18OK : packedTree18.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 86 20 4 :=
  .split 1 false packedTree1 packedTree18

private theorem packedTree19OK : packedTree19.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 86 20 4 :=
  .split 0 false packedTree0 packedTree19

private theorem packedTree20OK : packedTree20.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree19OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree20 from rfl]
  exact packedTree20OK

private theorem numeric310Collision5S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision5S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision5S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 0
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 1
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 2
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal.Checked5




open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.Checked1

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[875706404188578291975246150243205483331153202337741149912472223515323875176783239390793088878666017802627662543280818261384769636374744989542515943949705163748357030916334572029415313645662308264906815217409920626295993719112403634566758476781434757726681846248909904527218440087648389506656125383212715466468120576860157538654161352638724404615491910355321368613170594045377260850547997608785299324401591513097327,
  614412152864359806103706957678444933144510595901445769275144173575728199891326925828208589179198070379865801278977063873970684622107796903998809719391912587032401527841898657265926606479599469610235840946579178417131551602577917747670456465717652364619468035683549164055153776181011739241988291601810211765108274422261195223857217842522755568603163284922061374420039899978009928531258920348370992832747843538819695,
  587432814009646863614967019758306084100926051336013225599119115155178591866977216793945330587645457869907810148906110384194341833429255788116834884866842357414940903191293536314012765989810459172274869328894779190726718444766970004623257905977015649180555616959626321891894562009547111104746949316799122940832097673068566368122353604709682618392478919293732084194705018060593897697190721208673014732814438073382181,
  737489426734906321460492074842755991722115504980807059627899512295583077258440730831381722245245729654773077066156087220465009088894085872695130853902433068192439973430436238005550226472785110769960388394353064438811148860449351282709695874238288576012432462468116790416628467006713799335444378526183783136644804434921787380279063801366560973796197572473968154185444526615234473550122304639496101990766977868336300,
  5474841536250757986022911755734210262508599999699077710309912872628900606796000805459314656745588908079350429285493066349496441233302605335769596053559840161152445797682419050438229942928447093078944856900770225719206044723341386991216435462616990970572683034]

private def model : ClippedChartReplay 64 74 8 0 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(7245207/100000000:ℚ),(3132069/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(7245207/100000000:ℚ),(7245207/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1643773103059/2000000000000:ℚ),(42867897/100000000:ℚ),(6749121/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3313174358823/5000000000000:ℚ),(40733677/100000000:ℚ),(40733677/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1643773103059/2000000000000:ℚ),(6749121/100000000:ℚ),(42867897/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4109432758823/5000000000000:ℚ),(42867897/100000000:ℚ),(23741399/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(3132069/12500000:ℚ),(7245207/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4109432758823/5000000000000:ℚ),(23741399/100000000:ℚ),(42867897/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def tree : ClippedChartTree 74 8 0 :=
  .split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 12 10924303578088885109571703682425966398458963761878485570541791365343859345416465247227960026658017827466210360356707389118255820457258963874230883871570497973193313841521348483737354496 (-464682165937971043257/125000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 12 7322748964864040306830519105943413575644909590178951565185367492586562838104185422093327630042508222204465866035258083523584376382345716123555004735833612021666596187061113979098005760 (-464520804310908540249/125000000000000000000:ℚ) true))
  (.split 1 true
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1182945873385788895962761619541204110200510809085770235742412359092270229890107142749538733602435853146758036731073319349193055243336274200937701561217692499114060959969753724834228032538712467872569167218982239333221785542728658333684103888404737 (-374229625044281613/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1197367564398333354082371080646084997831160906826558982929217276783126493872144869463613887172275147526748579225087364152070792820468267823231658253578684372939002979650952290272907499782131814331001390020933181828988429958006961273416487133937921 (-37378969107220659999/10000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 511672171980125882896807013838903400019956645289884594666854540519415903539648682668961017804574466785979692272696664686835820485572561998499692303861247207396218724441650136300860352829711103581301040924504616526239594083116969645861068276158594 (-22780279763895263691/6250000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 669692497107983698787358243401278687193136477002507281010308258035404023822361140320640602703238845886626365662643328656411895653131909395227427905597524203106003002251878417667105562842732785373626991600889497051450319329420525380772698662011136 (-1878345351453702330171/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 478434854960014484570298087230211874930922891514201662140837306822819721535069796986812654494713454900871649641540478729020762420813512228330855572235272662933560294005241720113171900343331165508199105726413289055092280220008199710944825581113600 (-1880656970338958370147/500000000000000000000:ℚ) true))))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 13 67102572232656571340260974321912596622051181440717686233631468567290704552132758441725361265642426166824531672042775953822279462921446418417151364595680560627631445543173087843835786782736894200090753 (-1797924554713196976003/500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1274601795087017570629286037180466140403454036762989490807596074049340241013913631225402346112155449780128408876756326389779065113124127015494947811556880754149381165489784025174188472926160402538478644609181727857611338151876565582537479421853954 (-934253703087027919551/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1112244056805228498761341582440999580199491865209116727935595882857573928572843744972887376159200249263509487718079950144611081002054547719974217271646528680096777273418792578152352170312974664205222486561216033315129963950076411380112725541351553 (-1868086720990063421553/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 11 188773850071801962395605002491208269802955659449648233915648716415456735899210701499759743841716992736855012781709671499527198440903183283659813674770686093184122913026 (-115864303456925886417/31250000000000000000:ℚ) true)))
  (.split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 11 558872649123129818870561962827821152701992984522645770870144053898580037800808300486289134954455681337596601258628304946638827716214115521771022280327963616021668810881 (-90647686084922077179/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1348683018685410642580712910654838108386401756821284502902083269511125097097625982184802856401659301049461992343624830639291190501772059648850289471965015792657154170547650929723747284654152245351190190541879161746050875942814743103140481101742339 (-2341500751465400469/625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1129421955955444727403365776866548794792435191966713204640596119779717413127192190240467772766785193056182735836453704080139873936236056592079067665556802620190614575569645599662617845449911201886082867025639410269966281270128656696038143880536323 (-37517858276124459237/10000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 149425177101661519691038614470029320559963039165155183989212195659282942330371076341737299510764672880657976427399529070568797877108212258545882997802136239984262397230495395436067229691907711560272549170712492438401808460276673583250839954170115 (-181942219399666534389/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 6057370892223869880529644236627454456560320514423842192519097378724442227380973071261230303748757546697205860387122913558217953110659840815186385738296909059528215449012186681510419795963190712584486015440281944997705129144113796725043516227713 (-470243199227302115301/125000000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 15 101846380309904486927994657420141918934292246732126070549061956807622308894387510224206720938852083500396876873543096621299461955992124737289481183565757841158803683958289483717066277962280314679952122484868017039421030039514886405 (-1849892892087227024991/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1162042064889612578117971014044217151482275182055664436077855373397819300254245422668556083195813768284554068892755544846062230932440579311510298518374271419704895714703258665891430797632212296931880131966906151171943886410055176814213224908189825 (-1877274170925448448457/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 1152234873721695416701714501579579773799000484728917359050902960808393010210555001389656517007536659896115177983903393152530347519262304154180679887123969013798573264800492606811623683 (-938828607181092751941/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 13 1401328048344397766889692808088148608065712517753288992248487390524827787718537325150826108636787690650169833889712631066748096581615428897676873475927690904272875418818009826153540409045178502975617 (-463685246105531610051/125000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤74) (j : Fin n) :
    Fin 74 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough74 : ∀ j : Fin 10,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h74 : j.val<74
  · let offset : Fin 10 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough74 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 74 8 0 :=
  .leaf (decodeClippedLeaf 12 10924303578088885109571703682425966398458963761878485570541791365343859345416465247227960026658017827466210360356707389118255820457258963874230883871570497973193313841521348483737354496 (-464682165937971043257/125000000000000000000:ℚ) true)

private theorem packedTree0OK : packedTree0.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 74 8 0 :=
  .leaf (decodeClippedLeaf 12 7322748964864040306830519105943413575644909590178951565185367492586562838104185422093327630042508222204465866035258083523584376382345716123555004735833612021666596187061113979098005760 (-464520804310908540249/125000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 74 8 0 :=
  .split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1182945873385788895962761619541204110200510809085770235742412359092270229890107142749538733602435853146758036731073319349193055243336274200937701561217692499114060959969753724834228032538712467872569167218982239333221785542728658333684103888404737 (-374229625044281613/100000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1197367564398333354082371080646084997831160906826558982929217276783126493872144869463613887172275147526748579225087364152070792820468267823231658253578684372939002979650952290272907499782131814331001390020933181828988429958006961273416487133937921 (-37378969107220659999/10000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 511672171980125882896807013838903400019956645289884594666854540519415903539648682668961017804574466785979692272696664686835820485572561998499692303861247207396218724441650136300860352829711103581301040924504616526239594083116969645861068276158594 (-22780279763895263691/6250000000000000000:ℚ) true))

private theorem packedTree2OK : packedTree2.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 74 8 0 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 669692497107983698787358243401278687193136477002507281010308258035404023822361140320640602703238845886626365662643328656411895653131909395227427905597524203106003002251878417667105562842732785373626991600889497051450319329420525380772698662011136 (-1878345351453702330171/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 478434854960014484570298087230211874930922891514201662140837306822819721535069796986812654494713454900871649641540478729020762420813512228330855572235272662933560294005241720113171900343331165508199105726413289055092280220008199710944825581113600 (-1880656970338958370147/500000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 74 8 0 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 74 8 0 :=
  .split 1 false packedTree1 packedTree4

private theorem packedTree5OK : packedTree5.check model (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 74 8 0 :=
  .split 2 false packedTree0 packedTree5

private theorem packedTree6OK : packedTree6.check model ((tailRatioRanges (1:ℚ)).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 74 8 0 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 13 67102572232656571340260974321912596622051181440717686233631468567290704552132758441725361265642426166824531672042775953822279462921446418417151364595680560627631445543173087843835786782736894200090753 (-1797924554713196976003/500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1274601795087017570629286037180466140403454036762989490807596074049340241013913631225402346112155449780128408876756326389779065113124127015494947811556880754149381165489784025174188472926160402538478644609181727857611338151876565582537479421853954 (-934253703087027919551/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1112244056805228498761341582440999580199491865209116727935595882857573928572843744972887376159200249263509487718079950144611081002054547719974217271646528680096777273418792578152352170312974664205222486561216033315129963950076411380112725541351553 (-1868086720990063421553/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 11 188773850071801962395605002491208269802955659449648233915648716415456735899210701499759743841716992736855012781709671499527198440903183283659813674770686093184122913026 (-115864303456925886417/31250000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 74 8 0 :=
  .split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 11 558872649123129818870561962827821152701992984522645770870144053898580037800808300486289134954455681337596601258628304946638827716214115521771022280327963616021668810881 (-90647686084922077179/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1348683018685410642580712910654838108386401756821284502902083269511125097097625982184802856401659301049461992343624830639291190501772059648850289471965015792657154170547650929723747284654152245351190190541879161746050875942814743103140481101742339 (-2341500751465400469/625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1129421955955444727403365776866548794792435191966713204640596119779717413127192190240467772766785193056182735836453704080139873936236056592079067665556802620190614575569645599662617845449911201886082867025639410269966281270128656696038143880536323 (-37517858276124459237/10000000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 74 8 0 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 149425177101661519691038614470029320559963039165155183989212195659282942330371076341737299510764672880657976427399529070568797877108212258545882997802136239984262397230495395436067229691907711560272549170712492438401808460276673583250839954170115 (-181942219399666534389/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 6057370892223869880529644236627454456560320514423842192519097378724442227380973071261230303748757546697205860387122913558217953110659840815186385738296909059528215449012186681510419795963190712584486015440281944997705129144113796725043516227713 (-470243199227302115301/125000000000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 74 8 0 :=
  .split 2 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 74 8 0 :=
  .split 0 true packedTree7 packedTree10

private theorem packedTree11OK : packedTree11.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 74 8 0 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 15 101846380309904486927994657420141918934292246732126070549061956807622308894387510224206720938852083500396876873543096621299461955992124737289481183565757841158803683958289483717066277962280314679952122484868017039421030039514886405 (-1849892892087227024991/500000000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1162042064889612578117971014044217151482275182055664436077855373397819300254245422668556083195813768284554068892755544846062230932440579311510298518374271419704895714703258665891430797632212296931880131966906151171943886410055176814213224908189825 (-1877274170925448448457/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 1152234873721695416701714501579579773799000484728917359050902960808393010210555001389656517007536659896115177983903393152530347519262304154180679887123969013798573264800492606811623683 (-938828607181092751941/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 13 1401328048344397766889692808088148608065712517753288992248487390524827787718537325150826108636787690650169833889712631066748096581615428897676873475927690904272875418818009826153540409045178502975617 (-463685246105531610051/125000000000000000000:ℚ) true))

private theorem packedTree12OK : packedTree12.check model (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 74 8 0 :=
  .split 1 true packedTree11 packedTree12

private theorem packedTree13OK : packedTree13.check model ((tailRatioRanges (1:ℚ)).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 74 8 0 :=
  .split 0 false packedTree6 packedTree13

private theorem packedTree14OK : packedTree14.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree13OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree14 from rfl]
  exact packedTree14OK

private theorem numeric310Collision1S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision1S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model.core.signs i (model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Collision1S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j


end HlawkaSchatten.MiddlePrimal.Checked1




open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.Checked83

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[19424005834918947542949292405966525425768024492204965532615476091438115202783472672618594585309032582227367682733359560035496181966173796617461243517763518757863010816999071015596854470555949576813820194849274541192143733097070961688166377336128142082489437583232085916468386226053827710736032701954115991094398532220762713425596468338182200622152018867197216214036805878920997237597051290831028726981130667337360,
  619212915648343001992772681191213631010671282359940441319540895636910970184815716797155995751854481119162016024266626376143168475131266038805431158001113712598300328463354763918606709723568540220923345512527678434823082623981569380682270300355719322665863807004071680059359624310826906375793838320877898832026879836405551338212723362232948366542271684621220319911635843080655756137008879314525785930321965294280560,
  847742557223592651501674590837187595361653473683579409718706415411272175240594304619334449366515263000028617305564510967498659565034556654912059405176023607141296612885839770185254969090106996272989538442642517738636294275636331629000095442286414529065916188607815236986419474151310681511766029519276371673412024697418133960676258433372864076932273024551419782729821978465225547089159763499411150217349663756550925,
  589411975655975411603210177578167510636139917569177242078335406429295449689329638546579036106627799603369272501036364871516802265622829921943700674944475589559884051886488522948962451761356466055764414771900762321330260038473596674283017218438078989872004165054108423874931271341136170320551167356835852301070372829215125597861545552435341395232217211504267090279096191399380731538919489175952401013977872694262422,
  8051274771198719188406588432805279451491264737547528535815318513274003430078969741371841344125387860393808708094990928279178874867078947418661774998719472372975993662958594366948918328343587667239052046781918311087968075629444463252170432843666965402226929762772204958576233009134778191745051346685748992776559228717882955980455938710423267407210046096653014231873874404876306462839956384]

private def model : ClippedChartReplay 64 79 17 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![true,false,false],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8885005288073/10000000000000:ℚ),(381146319203/1250000000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(315852008789/2500000000000:ℚ),(-228891452421/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7170567224723/10000000000000:ℚ),(166721499107/312500000000:ℚ),(290125850099/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(315852008789/2500000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 79 17 4 :=
  .split 2 true
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 519603436537928527337759322655868442488975719628810552016266390233312604660779266792691087579241754369103190191637004728173765866687402150034312853874615930576347369160950684929667008873442329725607013980167748166847166282676422102665082407956609 (-229076763057420878637/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 910453556546447191062930468638042856864418610410237447801753376953414890310347967370541230946997776549715030182203253482413369283422839007537932805356088590586031896421999357775813550246296634780418146716521276320597249470213586569463900825809152 (-1876831680095227224627/500000000000000000000:ℚ) true)))
  (.split 2 false
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 759114868396579855455061605502540503655471016889247172463835065503517101135022376139925116374911310553704487113256604779930780679397303394083309702222794137192259790592962990442445001843365072629957040965923754123205605241696525167144871024034050 (-7452350678214724641/2000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1857256126051550079990575997450129942419167833806483742687810813103331686752266319686843192485335050624122251855562535664544577308721284945045464598510341322533578843951317669895840388803237916955348280293690734498341434597764422235524824801292417 (-5867143959277065243/1562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 978301124339627255881946099412286155581276182609006409975676665522654034201604594467365091547301948670563759724628165630282636187804925929364450532291911468137117142819654887284529264373802573982338355893838662862556763300175863338332181920678019 (-187123849027334949459/50000000000000000000:ℚ) true))))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 368733072214246695658474239554456000806294239400889598048837285808921190847436504515689888569562563055298696833349765703929582559468830461618296197533941514072938251802497299730518528682049096481393814514395568509050458225641126886936123385577602 (-180696059535249546153/50000000000000000000:ℚ) true))
  (.split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 665863728430010256878470082687091580620283279512661841913984832612311814218588567549435614393678346766157984510281322929518148180964571667386860594564078498922803696533287749836020601775976060331877504842290689601810512507266096520754979210477699 (-5818429355092640631/1562500000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1616822606775170768311707135372591609764862442036390497397333031231743067285707770724806644693684915843501740421949257935132170752854284481200931992788544555128633583209988570104324173945445247486657044083925556185667533606852115968382382722318466 (-938840347094290411263/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2097536359136767588991905398244607009514118627013101273292316990445107184269254690956229647717327401446271500502968827689024324537381954718064278214169982914561403528553077759019232540738963409849017942446504283959733127100031985455976529984639244 (-58607518741109548347/15625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1017750035414074202616465518532774801959212619349779596032895411112102184063262093139134240701996420184356998915840994550824405377836015883320381726720100945822879398909157714152668756490964788416672016443349489700221650448630947672907000123146371 (-1866117663613244807127/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1372713761293568613087971006326609815716870245064084007164968316163209915045630452691733281035257104732074098653053429380642986769230085467550302840347115458715118422154228414269187617126006296536628298649906116189139323872775780688927392672977167 (-940777483348339596999/250000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 606990839218721630106386264207981688399297258844182268040565416178378464855809416662223905182923464887590321560176417088396466627205875438898244180073338165922731168226291916806395900083514540237314566031819692312059344866939583006793300440350851 (-117681247831747262241/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1607961102110118494248806985762385336428659785696428079298307628624340396111807439649411965465641890595247188848260699155156902468874476477878561615259317374814707980335516325430096084602345652200796845146826645269653065413853161185032215287324928 (-467886551432572328661/125000000000000000000:ℚ) true)))))
  (.split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1360735350585115817317652313063282301228725494696967064893760177719137613673462449514993247081211684279792927195172631609319787941753525560627537758994615644649993709812408311436393487385675298714110329181579564231700898178894106346377629063983376 (-1853635386099227341839/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2050344659099972281573477377256749738131438558720942991273448984573775315445147239273407646401228182628851507850908557351323953994371923994326006554762818013750388522096662421432496512349667487800806135134787472644719169651085034543842717710262544 (-184183231929501199077/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2811804375728384774911807462717520554668967690312156657667811511729144625386715861326064248302863346884666653550547224857418794501448214190157590608592007046422352507159845939818025609682017503952042731314507231945433465728824251528327355965538575 (-1783960268912291593137/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2527182732260183629842729799324329065343253213849341355706419219334493171853208459215481752460660850316611473709352282373897837346323449391054517279583034239763160523274002286562549263021876572776713005612147025531046274820281749677530454924624128 (-1726560601160578191/500000000000000000:ℚ) true)))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤79) (j : Fin n) :
    Fin 79 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough79 : ∀ j : Fin 15,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h79 : j.val<79
  · let offset : Fin 15 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough79 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 79 17 4 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 519603436537928527337759322655868442488975719628810552016266390233312604660779266792691087579241754369103190191637004728173765866687402150034312853874615930576347369160950684929667008873442329725607013980167748166847166282676422102665082407956609 (-229076763057420878637/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 910453556546447191062930468638042856864418610410237447801753376953414890310347967370541230946997776549715030182203253482413369283422839007537932805356088590586031896421999357775813550246296634780418146716521276320597249470213586569463900825809152 (-1876831680095227224627/500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 79 17 4 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 759114868396579855455061605502540503655471016889247172463835065503517101135022376139925116374911310553704487113256604779930780679397303394083309702222794137192259790592962990442445001843365072629957040965923754123205605241696525167144871024034050 (-7452350678214724641/2000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1857256126051550079990575997450129942419167833806483742687810813103331686752266319686843192485335050624122251855562535664544577308721284945045464598510341322533578843951317669895840388803237916955348280293690734498341434597764422235524824801292417 (-5867143959277065243/1562500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 978301124339627255881946099412286155581276182609006409975676665522654034201604594467365091547301948670563759724628165630282636187804925929364450532291911468137117142819654887284529264373802573982338355893838662862556763300175863338332181920678019 (-187123849027334949459/50000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.check model (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 79 17 4 :=
  .leaf (decodeClippedLeaf 16 368733072214246695658474239554456000806294239400889598048837285808921190847436504515689888569562563055298696833349765703929582559468830461618296197533941514072938251802497299730518528682049096481393814514395568509050458225641126886936123385577602 (-180696059535249546153/50000000000000000000:ℚ) true)

private theorem packedTree2OK : packedTree2.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 79 17 4 :=
  .split 2 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 665863728430010256878470082687091580620283279512661841913984832612311814218588567549435614393678346766157984510281322929518148180964571667386860594564078498922803696533287749836020601775976060331877504842290689601810512507266096520754979210477699 (-5818429355092640631/1562500000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1616822606775170768311707135372591609764862442036390497397333031231743067285707770724806644693684915843501740421949257935132170752854284481200931992788544555128633583209988570104324173945445247486657044083925556185667533606852115968382382722318466 (-938840347094290411263/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2097536359136767588991905398244607009514118627013101273292316990445107184269254690956229647717327401446271500502968827689024324537381954718064278214169982914561403528553077759019232540738963409849017942446504283959733127100031985455976529984639244 (-58607518741109548347/15625000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1017750035414074202616465518532774801959212619349779596032895411112102184063262093139134240701996420184356998915840994550824405377836015883320381726720100945822879398909157714152668756490964788416672016443349489700221650448630947672907000123146371 (-1866117663613244807127/500000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false).bisect 0 false true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 79 17 4 :=
  .split 0 false packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 79 17 4 :=
  .leaf (decodeClippedLeaf 16 1372713761293568613087971006326609815716870245064084007164968316163209915045630452691733281035257104732074098653053429380642986769230085467550302840347115458715118422154228414269187617126006296536628298649906116189139323872775780688927392672977167 (-940777483348339596999/250000000000000000000:ℚ) true)

private theorem packedTree5OK : packedTree5.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 79 17 4 :=
  .split 1 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 79 17 4 :=
  .split 0 true packedTree1 packedTree6

private theorem packedTree7OK : packedTree7.check model ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 79 17 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 606990839218721630106386264207981688399297258844182268040565416178378464855809416662223905182923464887590321560176417088396466627205875438898244180073338165922731168226291916806395900083514540237314566031819692312059344866939583006793300440350851 (-117681247831747262241/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1607961102110118494248806985762385336428659785696428079298307628624340396111807439649411965465641890595247188848260699155156902468874476477878561615259317374814707980335516325430096084602345652200796845146826645269653065413853161185032215287324928 (-467886551432572328661/125000000000000000000:ℚ) true))

private theorem packedTree8OK : packedTree8.check model ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 79 17 4 :=
  .split 2 false packedTree7 packedTree8

private theorem packedTree9OK : packedTree9.check model (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 79 17 4 :=
  .split 1 false packedTree0 packedTree9

private theorem packedTree10OK : packedTree10.check model ((tailRatioRanges (1:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 79 17 4 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1360735350585115817317652313063282301228725494696967064893760177719137613673462449514993247081211684279792927195172631609319787941753525560627537758994615644649993709812408311436393487385675298714110329181579564231700898178894106346377629063983376 (-1853635386099227341839/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2050344659099972281573477377256749738131438558720942991273448984573775315445147239273407646401228182628851507850908557351323953994371923994326006554762818013750388522096662421432496512349667487800806135134787472644719169651085034543842717710262544 (-184183231929501199077/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2811804375728384774911807462717520554668967690312156657667811511729144625386715861326064248302863346884666653550547224857418794501448214190157590608592007046422352507159845939818025609682017503952042731314507231945433465728824251528327355965538575 (-1783960268912291593137/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2527182732260183629842729799324329065343253213849341355706419219334493171853208459215481752460660850316611473709352282373897837346323449391054517279583034239763160523274002286562549263021876572776713005612147025531046274820281749677530454924624128 (-1726560601160578191/500000000000000000:ℚ) true))

private theorem packedTree11OK : packedTree11.check model ((tailRatioRanges (1:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 79 17 4 :=
  .split 2 true packedTree10 packedTree11

private theorem packedTree12OK : packedTree12.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree11OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree12 from rfl]
  exact packedTree12OK

private theorem numeric310Collision83S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision83S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision83S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 0
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 1
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 2
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal.Checked83




open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.Checked85

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[512223871477520212852273154837851140190913907013181801816955588060739555799463563861303976282122997604358768687231001643580480954805297981693831537666864937139871249084335411134272066190034683487412481600171364435398868458814341584076190308039449736245748781170508449909143474347947019718693822993958242162506946719563198543042231262934881469780322915291462337896167514529293182602254560694633521641290494415618655,
  357583927673299445794401456374792846758747459881532751119551561086744981917613426398350076291823990505722412837010280179115613719665081385207020010433507795353829528377055265529170466401890495336401284591595692554113757232054050017617092476262956525794882819784201778018048802922914102384482450387351415162337175477087001119286885010700177137813460596921498101088625393937178633528580711459073118096024823683938588,
  787399834778251628640243353073514766653970047310436158748867002181152777305687124783249608681278754234244012145806811024742731150942751679502041842830388572991367159166956912245829590177346681282165171590276281021206883941725882162996324465223878213269290531181990063031607106948515954850044090177281360286180787068766890990276590955504410182695044510734115138231643920035535295293426395390185399669313903194624237,
  592891769249561705762692508022628603044802467904594181066421500817028292070788210882988251581987558031127663967013138320101615637064201086802235230372479243662345532712613001910768616733974413187031808079923805561735170439319971273817666086533534949218543342418664768330285377703322330072673259826611962018555356346619593978286408555006992556438406218132166473920961261416555076147679975250996778724255726507393221,
  227618760046367268493206959720416087135223814677672291617316770916024716988055]

private def model : ClippedChartReplay 64 67 13 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,false,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 67 13 4 :=
  .split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 662993122169724333540156963499625994287917663707178459200295291041819767001065838982941265752915596085264008646598501761232135612238907601186836148794877378351419797632302153212701631834344336482859728647287535000411520637607108560388574293164288 (-1856176462903263456981/500000000000000000000:ℚ) true))
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 388298875892443179536644291129432229495297674663069921557692719075272995088313446125107644958798242635680340760617614227732193490777214535488537660080531402297340428926001635751215823088473340407356441782264752418062602021607482552758391559987329 (-57620099938819583319/15625000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 953502987039197810200546604235594662802494537502620392899161818607436673080288126332358179503782981934323864055531616817944274838412764494708668449214655588172813367482984486721905999984058586916586151834106049012947039190921587382940636710822017 (-1879013131532005745499/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1532206884109288503604090427590709494422145774821081890418527262697339905439111957950573757394840713136496908140637918067599300069046029779351988226455837570260552401073832249739163354340096306813392862522342379574921455314156087397153653847712005 (-186577201772081410101/50000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 518123371756211646970126514932165778376972824167286142509038278765974818016723056355591712389670522086289766282881512334207567636648277546131173699189171693301604059883844089395770797506557486322158261993460645922293759443297510842933335313219713 (-452372674931026301541/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1332780455436276819204980651927421765980250326524755938747524818686908024204221851866694761239889120688389446697888960931471520636977292390279480845483926432457864579989169560902628658736744095654589281427209257474431806277176417104736535089963268 (-93851328154703293539/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1021372746817912589145956401491581915578510308895730701321124657520540397875318030370785481341329270242754910706561880948794054028740501430531804177152713888383314073123450060555236469666939737679697721621225283322611372985515352385466299286827267 (-1880182034872205428983/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1255451231588855149944725969000178422796131384593697500038418680946459215658536283729449982661368317255210357861615758775326412506506992957530556237272175886313720900071741948725176486000188467935804127673843267845584076854429009303690630845550853 (-376515056491535639949/100000000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1311339272698832050114372852522638420128523122550311393408941521861998923949410197192565465937337365184510555376375621936973750162091860007437524806683624938558494925218519366518844579228957540462473542119423538987705855410510426611124468834324737 (-468405320652696988971/125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2073473318333700667091980717785705266598680871881008397315240933409178213709330675867109162308793433824118148476622259183496280833120562187975949539380034827132039175843939033849852979639816938181296467607607651268177990302367022581986290720428162 (-370656341718812266791/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1952236157135294989690807184163162105351697511332665740208492146295026847510645959416176849377636801922638377018136835244019609637311194892349930974264709966535519618548791960637217875876997718124011366558924548074547423903508448668390412874158210 (-931325308985135002371/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3024075015108869069346122126098674950412214446609774774783419655286330817020924132592252125524656689733877528343430180828275644913106659413147133263436687316895830223602286820453054727401589429754927688234099094172256018917931596586386430100414593 (-1741515163858917639/500000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 1880629339923990557799111768403039574450090770402556799481571457375337912215649168701631047831212264890619290943475641641981014876504602012839288040979041588225316348605404473413868830598429059969767116498976577276235764610147317877945817908007042 (-1879453292031503217/500000000000000000:ℚ) true))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤67) (j : Fin n) :
    Fin 67 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough67 : ∀ j : Fin 3,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h67 : j.val<67
  · let offset : Fin 3 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough67 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 67 13 4 :=
  .leaf (decodeClippedLeaf 16 662993122169724333540156963499625994287917663707178459200295291041819767001065838982941265752915596085264008646598501761232135612238907601186836148794877378351419797632302153212701631834344336482859728647287535000411520637607108560388574293164288 (-1856176462903263456981/500000000000000000000:ℚ) true)

private theorem packedTree0OK : packedTree0.check model ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 67 13 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 388298875892443179536644291129432229495297674663069921557692719075272995088313446125107644958798242635680340760617614227732193490777214535488537660080531402297340428926001635751215823088473340407356441782264752418062602021607482552758391559987329 (-57620099938819583319/15625000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 953502987039197810200546604235594662802494537502620392899161818607436673080288126332358179503782981934323864055531616817944274838412764494708668449214655588172813367482984486721905999984058586916586151834106049012947039190921587382940636710822017 (-1879013131532005745499/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1532206884109288503604090427590709494422145774821081890418527262697339905439111957950573757394840713136496908140637918067599300069046029779351988226455837570260552401073832249739163354340096306813392862522342379574921455314156087397153653847712005 (-186577201772081410101/50000000000000000000:ℚ) true)))

private theorem packedTree1OK : packedTree1.check model (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 67 13 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 518123371756211646970126514932165778376972824167286142509038278765974818016723056355591712389670522086289766282881512334207567636648277546131173699189171693301604059883844089395770797506557486322158261993460645922293759443297510842933335313219713 (-452372674931026301541/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1332780455436276819204980651927421765980250326524755938747524818686908024204221851866694761239889120688389446697888960931471520636977292390279480845483926432457864579989169560902628658736744095654589281427209257474431806277176417104736535089963268 (-93851328154703293539/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1021372746817912589145956401491581915578510308895730701321124657520540397875318030370785481341329270242754910706561880948794054028740501430531804177152713888383314073123450060555236469666939737679697721621225283322611372985515352385466299286827267 (-1880182034872205428983/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1255451231588855149944725969000178422796131384593697500038418680946459215658536283729449982661368317255210357861615758775326412506506992957530556237272175886313720900071741948725176486000188467935804127673843267845584076854429009303690630845550853 (-376515056491535639949/100000000000000000000:ℚ) true))

private theorem packedTree2OK : packedTree2.check model (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 67 13 4 :=
  .split 1 true packedTree1 packedTree2

private theorem packedTree3OK : packedTree3.check model ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree2OK⟩

private def packedTree4 : ClippedChartTree 67 13 4 :=
  .split 0 false packedTree0 packedTree3

private theorem packedTree4OK : packedTree4.check model (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 67 13 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 1311339272698832050114372852522638420128523122550311393408941521861998923949410197192565465937337365184510555376375621936973750162091860007437524806683624938558494925218519366518844579228957540462473542119423538987705855410510426611124468834324737 (-468405320652696988971/125000000000000000000:ℚ) true))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 2073473318333700667091980717785705266598680871881008397315240933409178213709330675867109162308793433824118148476622259183496280833120562187975949539380034827132039175843939033849852979639816938181296467607607651268177990302367022581986290720428162 (-370656341718812266791/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1952236157135294989690807184163162105351697511332665740208492146295026847510645959416176849377636801922638377018136835244019609637311194892349930974264709966535519618548791960637217875876997718124011366558924548074547423903508448668390412874158210 (-931325308985135002371/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3024075015108869069346122126098674950412214446609774774783419655286330817020924132592252125524656689733877528343430180828275644913106659413147133263436687316895830223602286820453054727401589429754927688234099094172256018917931596586386430100414593 (-1741515163858917639/500000000000000000:ℚ) true)))

private theorem packedTree5OK : packedTree5.check model (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 67 13 4 :=
  .split 2 false packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((tailRatioRanges (1:ℚ)).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 67 13 4 :=
  .leaf (decodeClippedLeaf 16 1880629339923990557799111768403039574450090770402556799481571457375337912215649168701631047831212264890619290943475641641981014876504602012839288040979041588225316348605404473413868830598429059969767116498976577276235764610147317877945817908007042 (-1879453292031503217/500000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model ((tailRatioRanges (1:ℚ)).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 67 13 4 :=
  .split 2 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree8 from rfl]
  exact packedTree8OK

private theorem numeric310Collision85S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision85S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision85S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 0
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 1
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 2
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal.Checked85




open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.Checked41

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def model : ClippedChartReplay 64 39 10 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![true,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) 6112681813271552642206764728906378465625617035064683715423620961352052457407459623911898422547442175376085736067178777986565241726851735010682609491935698556997036594599537423753538767600654773054942581232037098574097156714438215860064886375706242041714403626515673741355901362690653090581374992046965765776121688485829508599680229437673711049276602677859860518533316619258221155579678548728237472067154935140720910174482122344279328826609639397379694761048261199341287925261000062141184288288844616252523922977940685686770450682116316632830188949388380474419583919852821287401051930741313786922213796113391355672506345987481456058973551956720396862212025166312362015719228717039984995845723989213419979709259433861173285161159705775160208808120768029516165558161596869900999972014919785525686320385499865483518077432172097808166695419930419855619913862131724269181926023513117138646828950251744441025548260918597396619446588482080618993452842090134201015934182505809236449632605255762916134156898479258523911 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 39 10 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 13 10486664324523098179396857467028937348854135070937282314801714940150641017594468109303061754515820095320815025770281531324220848531776801533069810711246062145746458664061301939844330348684248051884161 (-91139058286675902951/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 950849898702853010751738932746844806268593730581641918840807300981252613424031940903461835830148995980548236831296504848442125426206792199329839132043452890701984241449546709068486263297173015936387991847763634174299893706145515337859713963294976 (-235276198874804569857/62500000000000000000:ℚ) true)))
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 13 3376745352684080533871969299033684844237717280306934768885746214095791075778605356082836571637011888818750195596363890101336184683575176435116482325423542347340705345789154439757374906629927126405377 (-235355868387128884113/62500000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1042017648816187017962504537423010032761747500578680929202284856293263680922745072967608080507173455471166389646881437719893546352574933569417187007388229541314648820713742087793527220944050538078007210139609132619288969838491960489129025551290626 (-14648605849124311329/4000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 525258642091089295602024734124856954240216639712572076954345160840801081509022149655487734545232263097516404133536050584909409516454548274782341490146926790790466851201292900347300590486205737136772298579904590217607248828825997969161576034451585 (-1816926523773264468027/500000000000000000000:ℚ) true))))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 243485855695472848652119407169221088441599333740358732624896536812843368959190369804653464244676561165277562223661267728899679527070590614799661354763320630455418360021235144515347843051296272706583619445405515133506591367132231110089751587844352 (-11738274365656886067/3125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 11 507978152538590554734515946145155386939985831442724983195954734608473012824392442481446442972780277129811989805208411662532428091852167986915817795847752371383679930624 (-462168385705544407791/125000000000000000000:ℚ) true))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

private theorem numeric310Collision41S0 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision41S0 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision41S0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 0
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 1
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 2
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal.Checked41




open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.Checked64

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def model : ClippedChartReplay 64 43 10 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,false,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) 1034299125295233586063425114784053831086546902179442383541579781703436819284159339696623494095230874198508765971990394811674714093668665008230998378822550567316394320182555790416728151724942291478843410286402894389597718152969145078732095404350266339986599543893984827022554760821110231312189117733682564192966871760832908093374681703884566619961910513343538781506093179977708933791769073953835052175647279120271494013998808131885902104393387713440156963693395683713106824150259368185056340953458430420858799898048772921338145571319387967180161927831400310141790780089771605830550918992602567255952904172845901894726498441909127591413144792825632443555014858647054373591157270525153577895486537049758439719469265362453831435638619299963580526235316590227050127478467965975008871169875975444551588456896003479891584855654191237371870120626433662875269446810568069696051788959560188168126726123341072829772844059245892919484486328400004064785986446394429720679111566219394608950049288805425012673513557159950740018195365366241006445457798271120182210982371645091951946265066979958236488273609736499779939003509826055 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 43 10 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1219643186629417696666299212620239039373377916142251306348003979013559133195661242061412719882189354975351470138404347770975905587799498936179054699394013980671456642542298560769332379002907684464963909965600106450854472917614018186899452579021056 (-117446760889158714267/31250000000000000000:ℚ) true))
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 617761297437568324189749376891563600199302092937591716237827561832608722506436222659042512962848076476940665085115578100300608077415323322518828683708737331185188599431234129047646483700090392789961685594453035866663560260186828725943565553664258 (-4591267580581186419/1250000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2120972658677006347683414568219432061760733528932067154775419271495274395934706548490318030360191877875131870320886309549164495342309188366450887778001198564606041624927104258705521246110164947033189009038998372100344961790906201176678170320531716 (-116469642406358553351/31250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1447852828916034672966665368387504945924408228211567238760102337070469399341308809544213242007260200512840188057106583164510326774996818258346132901959858451568223319291222673275460268530958750002837034592613478079153907976463988541573895613190275 (-1855968179979881772201/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1744998514211203951454154530451244277240380138846024429913212102019568067486072919927330373904778616033270530955684487305956606445680665843081981738953996271131747307794062632573318909668539319947867979658084314343796129190345590282571409216336135 (-1877379112131532289331/500000000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2401796711644094640577588512848215627413482059481214360950580884976062639912021278324335355571834012673071732268466755231607781430458153536826556469707860572008372581346358482995333315864718603114935035304605559236088454717650119927568642697232640 (-117419079816849729999/31250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1665434437604581133639583585522463419007110025694859777487650661067306555112253872154737141672464227917272693321132266244410035218445213837002605084787625080351064047042072314933750190734554394622318065972315365318320859112311245884132922785181952 (-46878602631651142149/12500000000000000000:ℚ) true))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

private theorem numeric310Collision64S0 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision64S0 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision64S0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 0
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 1
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 2
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal.Checked64



open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.MiddlePrimal


theorem solution :
  (∀ (p K : ℝ), (31/10:ℝ)≤p → p≤(16/5:ℝ) → ∀ X : Matrix3,
    OrderedChart p (((112769/100000:ℚ):ℝ)) (((1204569/500000:ℚ):ℝ))
      (((877/1250:ℚ):ℝ)) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![false,true,true]] →
    tripleDeficit p K X<0 → SmallRowCutAt p K → False) ∧
  (∀ (p K : ℝ), (31/10:ℝ)≤p → p≤(16/5:ℝ) → ∀ X : Matrix3,
    OrderedChart p (((112769/100000:ℚ):ℝ)) (((1204569/500000:ℚ):ℝ))
      (((877/1250:ℚ):ℝ)) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,true,true]] →
    tripleDeficit p K X<0 → SmallRowCutAt p K → False) ∧
  (∀ (p K : ℝ), (31/10:ℝ)≤p → p≤(16/5:ℝ) → ∀ X : Matrix3,
    OrderedChart p (((112769/100000:ℚ):ℝ)) (((1204569/500000:ℚ):ℝ))
      (((877/1250:ℚ):ℝ)) X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,false],![true,false,true]] →
    tripleDeficit p K X<0 → SmallRowCutAt p K → False) ∧
  (∀ (p K : ℝ), (31/10:ℝ)≤p → p≤(16/5:ℝ) → ∀ X : Matrix3,
    OrderedChart p (((112769/100000:ℚ):ℝ)) (((1204569/500000:ℚ):ℝ))
      (((877/1250:ℚ):ℝ)) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![true,true,false]] →
    tripleDeficit p K X<0 → SmallRowCutAt p K → False) ∧
  (∀ (p K : ℝ), (31/10:ℝ)≤p → p≤(16/5:ℝ) → ∀ X : Matrix3,
    OrderedChart p (((112769/100000:ℚ):ℝ)) (((1204569/500000:ℚ):ℝ))
      (((877/1250:ℚ):ℝ)) X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,true,false],![true,true,false]] →
    tripleDeficit p K X<0 → SmallRowCutAt p K → False) ∧
  (∀ (p K : ℝ), (31/10:ℝ)≤p → p≤(16/5:ℝ) → ∀ X : Matrix3,
    OrderedChart p (((112769/100000:ℚ):ℝ)) (((1204569/500000:ℚ):ℝ))
      (((877/1250:ℚ):ℝ)) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![true,false,false]] →
    tripleDeficit p K X<0 → SmallRowCutAt p K → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p K hpL hpU X ordered failure cut
    exact HlawkaSchatten.MiddlePrimal.Checked5.physical310Collision5S0Grouped4Support16 p K hpL hpU X ordered failure cut
  · intro p K hpL hpU X ordered failure cut
    exact HlawkaSchatten.MiddlePrimal.Checked1.physical310Collision1S0Grouped4Support16 p hpL hpU X ordered
  · intro p K hpL hpU X ordered failure cut
    exact HlawkaSchatten.MiddlePrimal.Checked83.physical310Collision83S0Grouped4Support16 p K hpL hpU X ordered failure cut
  · intro p K hpL hpU X ordered failure cut
    exact HlawkaSchatten.MiddlePrimal.Checked85.physical310Collision85S0Grouped4Support16 p K hpL hpU X ordered failure cut
  · intro p K hpL hpU X ordered failure cut
    exact HlawkaSchatten.MiddlePrimal.Checked41.physical310Collision41S0 p K hpL hpU X ordered failure cut
  · intro p K hpL hpU X ordered failure cut
    exact HlawkaSchatten.MiddlePrimal.Checked64.physical310Collision64S0 p K hpL hpU X ordered failure cut

#print axioms solution
